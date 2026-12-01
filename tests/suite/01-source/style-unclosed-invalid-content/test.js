import { defineTest } from '#harness';

export default defineTest({
	spec: ["source.style.unclosed-invalid-content"],
	description: "A top-level style without an end tag whose content is not a style sheet: the style sheet syntax error is reported",
	kind: "compile-error",
	error: {"code":"css_expected_identifier"},
});
