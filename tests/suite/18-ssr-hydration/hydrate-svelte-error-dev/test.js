import { defineTest } from '#harness';

export default defineTest({
	spec: ['api.hydrate.svelte-error'],
	description: 'In development mode, with recover left at its default (true), a Svelte runtime error thrown during hydration is rethrown by hydrate and the component is not mounted again (hydrate only: tests hydrate failures)',
	kind: 'runtime',
	modes: ['hydrate'],
	compileOptions: { dev: true },
	runtimeError: 'state_descriptors_fixed',
	test({ target, instance, document, assert, logs }) {
		const { hydrate, Self } = instance.api;
		const d = document.createElement('div');
		d.innerHTML = target.innerHTML;
		globalThis.__ssr18_svelte_error = true;
		logs.length = 0;
		try {
			hydrate(Self, { target: d });
		} finally {
			globalThis.__ssr18_svelte_error = false;
			assert.deepEqual(logs, ['script']);
		}
	}
});
