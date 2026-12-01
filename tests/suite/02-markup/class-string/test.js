import { defineTest } from '#harness';

export default defineTest({
	spec: ["attr.class.string","attr.class.server"],
	description: "A class String is set as the class attribute",
	kind: "runtime",
	html: "<div class=\"a b\"></div><div class=\"c d\"></div><div class=\"e f\"></div>"
});
