import { defineTest } from '#harness';

export default defineTest({
	spec: ['props.id.early.placement'],
	description: '$props.id() may initialize one declarator of a multi-declarator declaration',
	kind: 'compile',
	warnings: []
});
