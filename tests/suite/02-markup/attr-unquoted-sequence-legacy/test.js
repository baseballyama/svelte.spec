import { defineTest } from '#harness';

export default defineTest({
	spec: ["attr.unquoted-sequence"],
	description: "In legacy mode an unquoted value with text and an expression is allowed",
	kind: "runtime",
	html: "<div a=\"b1d\"></div>"
});
