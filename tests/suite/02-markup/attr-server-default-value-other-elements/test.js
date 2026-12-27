import { defineTest } from '#harness';

export default defineTest({
	spec: ['attr.server.default-value'],
	description:
		'On elements other than input, server rendering outputs no attribute for defaultValue and defaultChecked, also when they come from a spread attribute or stand on a select with a value or a defaultValue (expected failure: the reference outputs defaultvalue and defaultchecked)',
	kind: 'ssr',
	html: '<p>t</p> <select><option selected="">a</option></select> <select><option selected="">a</option></select>'
});
