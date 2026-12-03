import { defineTest } from '#harness';

export default defineTest({
	spec: ['api.hydrate.no-output-no-recover'],
	description: 'hydrate with recover: false on an empty target throws hydration_failed (hydrate only: tests a crafted target)',
	kind: 'runtime',
	modes: ['hydrate'],
	runtimeError: 'hydration_failed',
	test({ instance, document }) {
		const { hydrate, Self } = instance.api;
		const d = document.createElement('div');
		hydrate(Self, { target: d, recover: false });
	}
});
