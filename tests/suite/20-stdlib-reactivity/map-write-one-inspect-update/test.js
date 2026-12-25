import { defineTest } from '#harness';

export default defineTest({
	spec: ['lib.reactivity.map.write-one-change', 'inspect.with.update'],
	description:
		'One set, delete or clear of a SvelteMap calls an $inspect callback that depends on several of its sources once (expected failure: the reference calls it for each source; no server mode: $inspect callbacks run once there)',
	kind: 'runtime',
	modes: ['client', 'hydrate'],
	compileOptions: { dev: true },

	test({ target, assert, logs }) {
		const [set, remove, clear] = target.querySelectorAll('button');
		logs.length = 0;
		set.click();
		assert.deepEqual(logs, ['update a,b 2 2']);
		logs.length = 0;
		remove.click();
		assert.deepEqual(logs, ['update a 1 undefined']);
		logs.length = 0;
		clear.click();
		assert.deepEqual(logs, ['update  0 undefined']);
	}
});
