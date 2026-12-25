import { defineTest } from '#harness';

export default defineTest({
	spec: ['legacy.state.each-item-assign'],
	description: 'After a keyed each block without an index is reordered, an iteration shows and assigns the element at its new index',
	kind: 'runtime',
	test({ target, assert, flushSync }) {
		const shown = () => [...target.querySelectorAll('button')].slice(1).map((b) => b.textContent).join(',');
		target.querySelector('button').click();
		flushSync();
		assert.equal(shown(), '2,1');
		target.querySelectorAll('button')[1].click();
		flushSync();
		assert.equal(shown(), '20,1');
		assert.equal(target.querySelector('p').textContent, '20,1');
	}
});
