import { defineTest } from '#harness';

export default defineTest({
	spec: ['api.misuse.new'],
	description: 'In development mode, calling a legacy-mode component (without compatibility.componentApi: 4) with new throws component_api_invalid_new and renders nothing',
	kind: 'runtime',
	modes: ['client'],
	compileOptions: { dev: true },
	runtimeError: 'component_api_invalid_new',
	test({ module, target, assert }) {
		try {
			module.run(target);
		} finally {
			assert.htmlEqual(target.innerHTML, '');
		}
	}
});
