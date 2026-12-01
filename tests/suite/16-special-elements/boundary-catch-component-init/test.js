import { defineTest } from '#harness';

export default defineTest({
	spec: ['svelte-boundary.catch.render', 'svelte-boundary.failed'],
	description: 'An error thrown by the script of a component in the content is handled and the failed snippet is rendered (client only: server rendering without transformError rethrows)',
	kind: 'runtime',
	modes: ['client'],
	html: '<p>failed: boom</p><p>after</p>'
});
