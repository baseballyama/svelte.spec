import { defineTest } from '#harness';

export default defineTest({
	spec: ['reactivity.set.self-invalidation.nested', 'reactivity.inv.no-lost-updates'],
	description: 'When a user effect re-runs in a flush and a $effect.pre it creates writes a source that the parent had read earlier in the run, the parent runs again with the new value',
	kind: 'runtime',
	modes: ['client', 'hydrate'],
	test({ target, assert, flushSync, logs }) {
		target.querySelector('button').click();
		flushSync();
		assert.deepEqual(logs, ['parent 0 0', 'parent 1 0', 'parent 1 1']);
		assert.htmlEqual(target.querySelector('p').innerHTML, '1');
	}
});
