import { defineTest } from '#harness';

export default defineTest({
	spec: ['scope.each', 'scope.shadowing'],
	description: 'The key expression of an each block is evaluated in the each scope: with a context named like an instance binding, each item gets its own key, so reordering the collection moves the existing nodes instead of updating them in place',
	kind: 'runtime',
	html: '<button>rotate</button><ul><li>a</li><li>b</li><li>c</li></ul>',

	test({ target, assert, flushSync }) {
		const before = [...target.querySelectorAll('li')];
		target.querySelector('button').click();
		flushSync();
		const after = [...target.querySelectorAll('li')];
		assert.deepEqual(after.map((li) => li.textContent), ['c', 'a', 'b']);
		assert.equal(after[0], before[2]);
		assert.equal(after[1], before[0]);
		assert.equal(after[2], before[1]);
	}
});
