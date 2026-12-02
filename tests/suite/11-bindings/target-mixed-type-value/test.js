import { defineTest } from '#harness';

export default defineTest({
	spec: ['bind.target.input-type'],
	description: 'A type attribute mixing text and an expression tag is allowed with bind:value',
	kind: 'compile',
	warnings: []
});
