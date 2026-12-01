import { defineTest } from '#harness';

export default defineTest({
	spec: ['component.snippet-conflict'],
	description: 'Near miss: a children snippet block may be accompanied by white space, comments and other snippet blocks',
	kind: 'compile',
	warnings: []
});
