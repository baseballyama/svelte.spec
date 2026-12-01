import { defineTest } from '#harness';

export default defineTest({
	spec: ["state.proxy.define-fixed"],
	description: "Defining an accessor property on a state proxy throws state_descriptors_fixed (client only: the server does not create state proxies)",
	kind: 'runtime',
	modes: ['client'],
	runtimeError: 'state_descriptors_fixed',

	test({ module }) {
		module.run();
	}
});
