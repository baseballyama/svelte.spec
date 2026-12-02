import { defineTest } from '#harness';

// ported from svelte/tests/runtime-legacy/samples/transition-js-each-keyed-unchanged and transition-js-each-unchanged
export default defineTest({
	spec: ['transition.intro.local', 'transition.outro.local'],
	description: 'Reordering the items of a keyed each block, or changing the values of an unkeyed one, adds and removes no item and plays no transition',
	kind: 'runtime',

	test({ target, assert, flushSync, logs }) {
		const [keyed, unkeyed] = target.querySelectorAll('section');
		const before = [...keyed.children, ...unkeyed.children];
		logs.length = 0;
		target.querySelector('button')?.click();
		flushSync();
		assert.deepEqual(logs, []);
		const k = [...keyed.children];
		assert.deepEqual([k[0], k[1], k[4], k[3], k[2]], before.slice(0, 5));
		assert.deepEqual([...unkeyed.children], before.slice(5));
		assert.deepEqual([...unkeyed.children].map((d) => d.textContent), ['1', '2', '5', '4', '3']);
	}
});
