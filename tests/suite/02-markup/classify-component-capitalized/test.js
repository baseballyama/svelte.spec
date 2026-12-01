import { defineTest } from '#harness';

export default defineTest({
	spec: ["markup.classify.component-capitalized"],
	description: "A capitalized tag name is a component",
	kind: "runtime",
	html: "<p>widget</p>"
});
