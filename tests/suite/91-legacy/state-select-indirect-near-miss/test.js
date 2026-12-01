import { defineTest } from '#harness';

export default defineTest({
	spec: ['legacy.state.select-indirect'],
	description: 'Near miss: without bind:value on the select, a mutation of another binding does not invalidate the collection (legacy state) of its options',
	kind: 'runtime',
	test({ target, assert, flushSync }) {
		target.querySelector('button').click();
		flushSync();
		assert.equal(target.querySelector('p').textContent, 'X');
		assert.deepEqual([...target.querySelectorAll('option')].map((o) => o.textContent), ['a', 'b']);
	}
});
