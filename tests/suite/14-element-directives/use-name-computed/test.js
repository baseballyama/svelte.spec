import { defineTest } from '#harness';

export default defineTest({
	spec: ["use.name.computed"],
	description: "A name part that is not an ASCII identifier is accessed as a computed property",
	kind: 'runtime',
	html: '<p>dashed</p><p title="digit"></p>',
	ssrHtml: '<p></p><p></p>'
});
