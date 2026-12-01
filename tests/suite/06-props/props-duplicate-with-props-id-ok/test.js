import { defineTest } from '#harness';

export default defineTest({
	spec: ['props.early.duplicate'],
	description: '$props() and $props.id() may both appear in one component',
	kind: 'compile',
	warnings: []
});
