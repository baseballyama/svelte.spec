import { defineTest } from '#harness';

export default defineTest({
	spec: ['api.misuse.legacy-methods'],
	description: 'In development mode, calling $set on the exports of a mounted legacy-mode component throws component_api_changed',
	kind: 'runtime',
	modes: ['client'],
	compileOptions: { dev: true },
	runtimeError: 'component_api_changed',
	test({ module, target }) {
		module.call(target, '$set');
	}
});
