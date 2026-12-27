import { defineTest } from '#harness';

export default defineTest({
	spec: ['svelte-boundary.catch.update'],
	description:
		'An exception thrown while the pending snippet of a boundary is first rendered after mount is handled by the boundary itself, not by the enclosing one (client only: the snippet throws on the server too)',
	kind: 'runtime',
	modes: ['client'],
	compileOptions: { experimental: { async: true } },
	async test({ target, flushSync, tick, logs, assert }) {
		await tick();
		flushSync();
		assert.htmlEqual(target.innerHTML, '<p>failed no</p><p>after</p>');
		assert.deepEqual(logs, ['inner no']);
	}
});
