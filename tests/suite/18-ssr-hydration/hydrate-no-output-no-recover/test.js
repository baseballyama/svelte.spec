import { defineTest } from '#harness';

export default defineTest({
	spec: ['api.hydrate.no-output-no-recover'],
	description: 'hydrate with recover: false on a target that contains only HTML not produced by server rendering throws hydration_failed (hydrate only: tests a crafted target)',
	kind: 'runtime',
	modes: ['hydrate'],
	runtimeError: 'hydration_failed',
	test({ instance, document }) {
		const { hydrate, Self } = instance.api;
		const d = document.createElement('div');
		d.innerHTML = '<p class="a">L</p> <button>0</button>';
		hydrate(Self, { target: d, recover: false });
	}
});
