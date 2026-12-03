import { defineTest } from '#harness';

export default defineTest({
	spec: ["html.autoclose.direct-only"],
	description: "A closing start tag inside a block does not close the element enclosing the block (client only: the HTML parser restructures the nested li of the server output, which is why node_invalid_placement_ssr is emitted, so server and hydrate cannot produce this DOM)",
	kind: "runtime",
	modes: ["client"],
	html: "<ul><li>a<li>b</li></li></ul>",
	warnings: ["node_invalid_placement_ssr"]
});
