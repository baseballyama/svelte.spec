import { defineTest } from '#harness';

export default defineTest({
	spec: ['props.id.unique', 'props.id.client-distinct', 'props.id.hydration'],
	description: 'The id of an instance does not change when its props change; an instance created again by a key block gets a new, distinct id',
	kind: 'runtime',

	test({ target, assert, flushSync }) {
		const [update, recreate] = target.querySelectorAll('button');
		const id = () => target.querySelector('p').textContent;
		const first = id();
		update.click();
		flushSync();
		assert.equal(target.querySelector('p').dataset.n, '1');
		assert.equal(id(), first);
		recreate.click();
		flushSync();
		const second = id();
		assert.notEqual(second, first);
		recreate.click();
		flushSync();
		assert.notEqual(id(), first);
		assert.notEqual(id(), second);
	}
});
