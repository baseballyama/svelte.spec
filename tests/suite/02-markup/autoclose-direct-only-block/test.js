import { defineTest } from '#harness';

export default defineTest({
	spec: ["html.autoclose.direct-only"],
	description: "A closing start tag inside a block does not close the element enclosing the block",
	kind: "runtime",
	modes: ["client"],
	html: "<ul><li>a<li>b</li></li></ul>",
	warnings: ["node_invalid_placement_ssr"]
});
