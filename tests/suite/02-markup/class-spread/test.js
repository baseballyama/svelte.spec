import { defineTest } from '#harness';

export default defineTest({
	spec: ["attr.class.spread"],
	description: "A class property of a spread is converted like a class attribute",
	kind: "runtime",
	html: "<div class=\"a b\"></div>"
});
