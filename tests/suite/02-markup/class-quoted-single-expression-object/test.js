import { defineTest } from '#harness';

export default defineTest({
	spec: ["attr.warning.quoted","attr.class.quoted-expression"],
	description: "A quoted single expression in class on a regular element is converted to a String, not resolved as the unquoted form is; no warning is emitted",
	kind: "runtime",
	html: "<p class=\"[object Object]\">a</p><p class=\"a\">b</p>",
	warnings: []
});
