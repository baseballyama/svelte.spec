import { defineTest } from '#harness';

export default defineTest({
spec: ['source.module.runes', 'source.module.evaluation'],
	description: 'Runes in a Svelte module have their runes meaning',
	kind: 'runtime',

	test({ module, assert }) {
		const before = module.counter.count;
		module.increment();
		assert.equal(module.counter.count, before + 1);
		assert.equal(module.getDoubled(), (before + 1) * 2);
	},

	testServer({ module, assert }) {
		const before = module.counter.count;
		module.increment();
		assert.equal(module.getDoubled(), (before + 1) * 2);
	}
});
