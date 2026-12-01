import { defineTest } from '#harness';

export default defineTest({
	spec: ['renderer.cross.connection-error'],
	description: 'An exception thrown by embed propagates as an error of the rendering, and is handled by a surrounding svelte:boundary (server mode excluded: the component that uses a custom renderer does not render on the server, so the boundary does not fail there)',
	kind: 'runtime',
	modes: ['client', 'hydrate'],
	compileOptions: { experimental: { customRenderer: true } },
	html: '<p>failed: nope</p>'
});
