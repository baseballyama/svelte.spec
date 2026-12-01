import { defineTest } from '#harness';

export default defineTest({
	spec: ["attr.class.array"],
	description: "An array class value is flattened and falsy entries skipped",
	kind: "runtime",
	html: "<div class=\"a b c d 1\"></div>"
});
