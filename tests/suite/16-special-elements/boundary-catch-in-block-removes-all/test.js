import { defineTest } from '#harness';

export default defineTest({
	spec: ['svelte-boundary.catch.render', 'svelte-boundary.remove-content'],
	description: 'An exception thrown by a component script inside an if block in the content removes all of the content, including the nodes before the block (client only: the server has no transformError)',
	kind: 'runtime',
	modes: ['client'],
	html: '<p>error occurred</p><p>after</p>'
});
