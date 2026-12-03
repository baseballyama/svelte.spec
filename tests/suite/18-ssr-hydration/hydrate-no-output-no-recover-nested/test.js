import { defineTest } from '#harness';

export default defineTest({
	spec: ['api.hydrate.no-output-no-recover'],
	description: 'hydrate with recover: false on a target that contains the server output only inside another element throws hydration_failed (hydrate only: tests a crafted target)',
	kind: 'runtime',
	modes: ['hydrate'],
	runtimeError: 'hydration_failed',
	test({ target, instance, document }) {
		const { hydrate, Self } = instance.api;
		const d = document.createElement('div');
		d.innerHTML = '<div>' + target.innerHTML + '</div>';
		hydrate(Self, { target: d, recover: false });
	}
});
