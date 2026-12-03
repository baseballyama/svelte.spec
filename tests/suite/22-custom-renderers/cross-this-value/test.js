import { defineTest } from '#harness';

export default defineTest({
	spec: ['renderer.cross.embed', 'renderer.cross.host'],
	description: 'embed is called with the guest renderer as this value, and host with the host renderer as this value; the renderer defines them as methods that compare this with the renderer object',
	kind: 'runtime',
	compileOptions: { experimental: { customRenderer: true } },
	html: '<custom-root></custom-root> <p>after</p>',
	ssrHtml: '<p>after</p>',
	test({ assert, instance }) {
		assert.deepEqual(instance.calls, [
			['embed', true],
			['host', true]
		]);
	}
});
