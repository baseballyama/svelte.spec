import { defineTest } from '#harness';

export default defineTest({
	spec: ['reactivity.derived.self-reference', 'reactivity.derived.inert'],
	description: 'The function of a derived that already has a value destroys the owner of the derived and then reads the derived: in development mode too, the read returns the last value and warns, instead of throwing (client: deriveds have no owner on the server)',
	kind: 'runtime',
	modes: ['client'],
	compileOptions: { dev: true },
	runtimeWarnings: ['derived_inert'],
	test({ module, assert }) {
		module.start();
		assert.equal(module.get(), 'first');
		module.set(1);
		assert.equal(module.get(), 'again first');
	}
});
