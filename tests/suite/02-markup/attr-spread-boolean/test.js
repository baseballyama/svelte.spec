import { defineTest } from '#harness';

export default defineTest({
	spec: ["attr.spread.boolean"],
	description: "Boolean attribute names in a spread are applied through the property",
	kind: "runtime",
	html: "<input required=\"\">"
});
