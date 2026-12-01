import { defineTest } from '#harness';

export default defineTest({
	spec: ['svelte-boundary.failed'],
	description: 'The failed property may be given as an attribute whose value is a snippet (client only)',
	kind: 'runtime',
	modes: ['client'],
	html: '<p>fallback x</p>'
});
