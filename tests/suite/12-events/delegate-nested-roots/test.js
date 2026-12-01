import { defineTest } from '#harness';

export default defineTest({
	spec: ["event.delegate.nested-roots"],
	description: "An event crossing two delegation roots runs each delegated handler once",
	kind: 'runtime',
	compileOptions: { runes: true },
	modes: ['client', 'hydrate'],
	test({ target, assert, logs, flushSync }) {
		flushSync();
		target.querySelector('button').click();
		assert.deepEqual(logs, ['inner', 'container', 'outer']);
	}
});
