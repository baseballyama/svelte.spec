import { defineTest } from '#harness';

export default defineTest({
	spec: ['api.hydrate.mismatch-no-recover', 'hydrate.mismatch.warning'],
	description: 'hydrate with recover: false emits hydration_mismatch and throws hydration_failed on a hydration mismatch (hydrate only: tests a crafted target)',
	kind: 'runtime',
	modes: ['hydrate'],
	runtimeWarnings: ['hydration_mismatch'],
	runtimeError: 'hydration_failed',
	test({ target, instance, document }) {
		const { hydrate, Self } = instance.api;
		const d = document.createElement('div');
		const i = target.innerHTML.lastIndexOf('</button>') + '</button>'.length;
		d.innerHTML = target.innerHTML.slice(0, i) + '<i>x</i>' + target.innerHTML.slice(i);
		hydrate(Self, { target: d, recover: false });
	}
});
