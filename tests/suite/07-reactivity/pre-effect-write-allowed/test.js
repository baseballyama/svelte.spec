import { defineTest } from '#harness';

export default defineTest({
	spec: ['reactivity.set.effects-may-write'],
	description: 'A $effect.pre may write state; the write schedules the effects that read it like any other write, in the same flush',
	kind: 'runtime',
	modes: ['client', 'hydrate'],
	html: '<button>inc</button><p>0</p>',
	test({ target, assert, flushSync, logs }) {
		target.querySelector('button').click();
		flushSync();
		assert.htmlEqual(target.querySelector('p').innerHTML, '10');
		assert.deepEqual(logs, ['effect 0', 'effect 10']);
	}
});
