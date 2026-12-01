import { defineTest } from '#harness';

export default defineTest({
	spec: ['props.early.identifier'],
	description: '$props() may be assigned to a plain identifier',
	kind: 'compile',
	warnings: []
});
