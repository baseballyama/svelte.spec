import { defineTest } from '#harness';

export default defineTest({
	spec: ['api.hydrate.svelte-error'],
	description: 'A Svelte runtime error thrown during hydration is rethrown by hydrate without mounting again, whatever recover is (hydrate only: tests hydrate failures)',
	kind: 'runtime',
	modes: ['hydrate'],
	runtimeError: 'state_descriptors_fixed',
	test({ target, instance, document, assert, logs }) {
		const { hydrate, Self } = instance.api;
		const html = target.innerHTML;
		const d = document.createElement('div');
		d.innerHTML = html;
		globalThis.__ssr18_svelte_error = true;
		logs.length = 0;
		let error = null;
		try {
			hydrate(Self, { target: d, recover: false });
		} catch (e) {
			error = e;
		}
		assert.ok(error instanceof Error);
		assert.deepEqual(logs, ['script']);
		logs.length = 0;
		d.innerHTML = html;
		try {
			hydrate(Self, { target: d });
		} finally {
			globalThis.__ssr18_svelte_error = false;
			assert.deepEqual(logs, ['script']);
		}
	}
});
