import { defineTest } from '#harness';

export default defineTest({
	spec: ["event.delegate.same-node"],
	description: "A node's delegated handler runs after the managed and native listeners on that node, before managed listeners of ancestors",
	kind: 'runtime',
	compileOptions: { runes: true },
	modes: ['client', 'hydrate'],
	test({ target, assert, logs }) {
		target.querySelector('button').click();
		assert.deepEqual(logs, ['managed same', 'native same', 'delegated same', 'managed parent']);
	}
});
