import { defineTest } from '#harness';

const own = (logs) => logs.filter((entry) => Array.isArray(entry) && entry[0] === 'sum');

export default defineTest({
	spec: ['inspect.trace.transparent'],
	description: 'Nested traced functions return their values, and a traced effect still depends on the private class state and the store it reads (adapted from runtime-runes/inspect-trace-nested, inspect-trace-class and inspect-trace-store; no server mode: effects do not run on the server)',
	kind: 'runtime',
	modes: ['client', 'hydrate'],
	compileOptions: { dev: true },

	test({ target, assert, flushSync, logs }) {
		const [cls, store] = target.querySelectorAll('button');
		cls.click();
		flushSync();
		store.click();
		flushSync();
		assert.deepEqual(own(logs), [['sum', 10], ['sum', 11], ['sum', 12]]);
	}
});
