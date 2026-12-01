import { defineTest } from '#harness';

export default defineTest({
	spec: ["markup.classify.regular"],
	description: "A lowercase tag name is a regular element even if a component with that name is in scope",
	kind: "runtime",
	html: "<widget>function</widget>"
});
