import { defineTest } from '#harness';

export default defineTest({
	spec: ["html.autoclose.start-tag"],
	description: "A tbody start tag closes the open thead; the tbody becomes its sibling",
	kind: 'runtime',
	html: "<table><thead><tr><td>a</td></tr></thead><tbody><tr><td>b</td></tr></tbody></table>"
});
