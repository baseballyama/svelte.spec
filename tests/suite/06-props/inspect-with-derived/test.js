import { defineTest } from '#harness';

export default defineTest({
	spec: ['inspect.with.init', 'inspect.with.update'],
	description: 'Inspecting a derived calls the callback with each new value of the derived (ported from runtime-runes/inspect-derived; no server mode: the test clicks a button)',
	kind: 'runtime',
	modes: ['client', 'hydrate'],
	compileOptions: { dev: true },

	test({ target, assert, flushSync, logs }) {
		const button = target.querySelector('button');
		button.click();
		flushSync();
		button.click();
		flushSync();
		assert.deepEqual(logs, [['init', 'X'], ['update', 'XX'], ['update', 'XXX']]);
	}
});
