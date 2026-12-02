import { defineTest } from '#harness';

export default defineTest({
	spec: ['inspect.deep', 'inspect.with.update'],
	description: 'Adding a property to an inspected object or an element to an inspected array causes an update (ported from runtime-runes/inspect-new-property; no server mode: the test clicks a button)',
	kind: 'runtime',
	modes: ['client', 'hydrate'],
	compileOptions: { dev: true },

	test({ target, assert, logs }) {
		target.querySelector('button').click();
		assert.deepEqual(logs, [
			['obj', 'init', '{}'],
			['array', 'init', '[]'],
			['obj', 'update', '{"x":"hello"}'],
			['array', 'update', '["hello"]']
		]);
	}
});
