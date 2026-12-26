import { defineTest } from '#harness';

export default defineTest({
	spec: ['reactivity.inv.no-lost-updates', 'reactivity.effect.eager-block'],
	description: 'A branch that a user effect deselects and a pre effect of the next batch selects again stays, and its user effect, which was passed over, runs with the new value',
	kind: 'runtime',
	modes: ['client', 'hydrate'],
	test({ target, assert, flushSync, logs }) {
		const p = target.querySelector('p');
		logs.length = 0;
		target.querySelector('button').click();
		flushSync();
		assert.equal(target.querySelector('p'), p);
		assert.deepEqual(logs, ['child 1']);
	}
});
