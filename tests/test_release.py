from scripts.make_release import ROOT, _ignore


def test_release_ignores_local_build_metadata() -> None:
    root_ignored = _ignore(str(ROOT), ["package.egg-info", ".lake", ".build", "_out"])
    formalization_ignored = _ignore(str(ROOT / "formalization"), ["output"])
    paper_ignored = _ignore(
        str(ROOT / "paper"),
        ["main.bbl-SAVE-ERROR", "main.bcf-SAVE-ERROR"],
    )

    assert "package.egg-info" in root_ignored
    assert {".lake", ".build", "_out"} <= root_ignored
    assert formalization_ignored == {"output"}
    assert paper_ignored == {"main.bbl-SAVE-ERROR", "main.bcf-SAVE-ERROR"}
