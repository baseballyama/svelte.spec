import { defineTest } from '#harness';

export default defineTest({
	spec: ['api.misuse.legacy-methods'],
	description: 'In development mode, the exports object of a mounted legacy-mode component has $set, $on and $destroy beside its own exports; each of them throws component_api_changed and has no effect',
	kind: 'runtime',
	modes: ['client'],
	compileOptions: { dev: true },
	runtimeError: 'component_api_changed',
	test({ module, target, assert }) {
		const { keys, codes, greet, html } = module.run(target);
		assert.deepEqual(keys, ['$set', '$on', '$destroy']);
		assert.deepEqual(codes, ['$set threw', '$on threw', '$destroy threw']);
		assert.equal(greet, 'hi x');
		assert.htmlEqual(html, '<p>x</p>');
		module.destroy(target);
	}
});
