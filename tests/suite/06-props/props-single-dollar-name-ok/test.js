import { defineTest } from '#harness';

export default defineTest({
	spec: ['props.early.illegal-name'],
	description: 'A prop name starting with a single $ is accepted when renamed',
	kind: 'compile',
	warnings: []
});
