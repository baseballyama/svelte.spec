import { defineTest } from '#harness';

export default defineTest({
	spec: ['bind.target.input-type'],
	description: 'bind:this accepts a dynamic type attribute',
	kind: 'compile',
	warnings: []
});
