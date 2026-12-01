import { defineTest } from '#harness';

export default defineTest({
	spec: ["html.autoclose.direct-only"],
	description: "A closing start tag inside a nested element does not close the outer element",
	kind: "runtime",
	html: "<ul><li><span><li>x</li></span></li></ul>",
	warnings: []
});
