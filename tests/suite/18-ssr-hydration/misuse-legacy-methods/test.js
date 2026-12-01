import { defineTest } from '#harness';

export default defineTest({
	spec: ['api.misuse.legacy-methods'],
	description: 'In development mode, the exports of a mounted component have $set, $on and $destroy, which throw component_api_changed',
	kind: 'runtime',
	modes: ['client'],
	compileOptions: { dev: true },
	runtimeError: 'component_api_changed',
	test({ module, target, assert }) {
		const { app, keys, thrown } = module.run(target);
		assert.deepEqual(keys, ['$set', '$on', '$destroy']);
		assert.deepEqual(thrown, ['$set', '$on']);
		app.$destroy();
	}
});
