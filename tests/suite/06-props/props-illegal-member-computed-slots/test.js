import { defineTest } from '#harness';

export default defineTest({
	spec: ['props.early.illegal-member'],
	description: 'A computed member access whose key is the identifier $$slots is not affected',
	kind: 'compile',
	warnings: []
});
