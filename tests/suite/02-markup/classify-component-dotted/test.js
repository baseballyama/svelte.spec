import { defineTest } from '#harness';

export default defineTest({
	spec: ["markup.classify.component-dotted"],
	description: "A dotted lowercase tag name is a component",
	kind: "runtime",
	html: "<p>widget</p>"
});
