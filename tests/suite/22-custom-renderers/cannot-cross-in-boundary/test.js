import { defineTest } from '#harness';

export default defineTest({
	spec: ['renderer.cross.error'],
	description: 'The renderer_cannot_cross error is handled by a surrounding svelte:boundary like any other rendering error (server mode excluded: the component that uses a custom renderer does not render on the server)',
	kind: 'runtime',
	modes: ['client', 'hydrate'],
	compileOptions: { experimental: { customRenderer: true } },
	html: '<p>failed</p>'
});
