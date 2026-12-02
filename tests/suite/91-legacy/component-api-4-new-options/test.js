import { defineTest } from '#harness';

export default defineTest({
	spec: ['legacy.api.v4.new', 'legacy.api.v4.destroy'],
	description: 'new with the Svelte 4 options anchor and context mounts before the anchor with the given context; $destroy runs onDestroy and removes the nodes',
	kind: 'runtime',
	modes: ['client'],
	compileOptions: { compatibility: { componentApi: 4 } },
	test({ assert, logs }) {
		assert.deepEqual(logs, [
			'<span>first</span><p>L 1</p><span>last</span>',
			'destroyed',
			'<span>first</span><span>last</span>'
		]);
	}
});
