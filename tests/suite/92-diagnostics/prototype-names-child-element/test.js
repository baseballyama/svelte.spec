import { defineTest } from '#harness';

export default defineTest({
	spec: ['html.autoclose.start-tag'],
	description: 'An element whose name is the name of a property of Object.prototype can contain another element: no start tag closes it (the spread attributes keep the accessibility checks of required attributes out of the test)',
	kind: 'compile',
	warnings: []
});
