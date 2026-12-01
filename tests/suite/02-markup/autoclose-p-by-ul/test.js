import { defineTest } from '#harness';

export default defineTest({
	spec: ["html.autoclose.start-tag"],
	description: "A ul start tag closes the open p",
	kind: 'runtime',
	html: "<p>a</p><ul><li>b</li></ul>"
});
