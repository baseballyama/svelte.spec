import { defineTest } from '#harness';

export default defineTest({
	spec: ['bind.target.select-multiple'],
	description: 'bind:this accepts a dynamic multiple attribute',
	kind: 'compile',
	warnings: []
});
