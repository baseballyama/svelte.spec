import { defineTest } from '#harness';

export default defineTest({
	spec: ["state.proxy.prototype-fixed"],
	description: "Setting the prototype of an array state proxy throws state_prototype_fixed (client only: the server does not create state proxies)",
	kind: 'runtime',
	modes: ['client'],
	runtimeError: 'state_prototype_fixed',

	test({ module }) {
		module.run();
	}
});
