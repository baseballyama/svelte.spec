import { defineTest } from '#harness';

export default defineTest({
	spec: ["markup.self-closing.empty"],
	description: "A self-closing non-void element is empty; following content is its sibling",
	kind: "runtime",
	html: "<div><span></span>after</div>"
});
