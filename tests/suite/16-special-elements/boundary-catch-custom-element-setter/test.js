import { defineTest } from '#harness';

export default defineTest({
	spec: ['svelte-boundary.catch.render'],
	description: 'An exception thrown by a property setter of a custom element while attributes are applied (on mount or hydration) is handled by the boundary',
	kind: 'runtime',
	ssrHtml: '<spec16-throwing-element value="boom"></spec16-throwing-element><p>after</p>',
	html: '<p>failed: setter error</p><p>after</p>'
});
