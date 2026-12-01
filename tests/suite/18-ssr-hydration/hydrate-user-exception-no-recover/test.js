import { defineTest } from '#harness';

export default defineTest({
	spec: ['api.hydrate.user-exception-no-recover'],
	description: 'A user exception during hydration with recover: false makes hydrate throw hydration_failed (hydrate only: tests hydrate failures)',
	kind: 'runtime',
	modes: ['hydrate'],
	test({ target, instance, document }) {
		const { hydrate, Self } = instance.api;
		const d = document.createElement('div');
		d.innerHTML = target.innerHTML;
		globalThis.__ssr18_fail = 1;
		try {
			hydrate(Self, { target: d, recover: false });
		} finally {
			globalThis.__ssr18_fail = 0;
		}
	},
	runtimeError: 'hydration_failed'
});
