import { defineTest } from '#harness';

export default defineTest({
	spec: ["snippet.scope.recursion"],
	description: "A snippet can render itself, and two snippets can render each other",
	kind: "runtime",
	html: "<p><span>3</span><span>2</span><span>1</span><b>!</b></p><p>eoeo</p>"
});
