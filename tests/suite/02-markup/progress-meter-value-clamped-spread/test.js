import { defineTest } from '#harness';

export default defineTest({
	spec: ['attr.runtime.update', 'attr.spread.update'],
	description: 'A changed numeric value of a progress or meter element is applied even if the value property, which is clamped to max, already reads the same number (spread attributes)',
	kind: 'runtime',
	modes: ['client', 'hydrate'],

	test({ target, assert, flushSync }) {
		const [lower, raise] = target.querySelectorAll('button');
		const elements = [target.querySelector('progress'), target.querySelector('meter')];
		flushSync(() => lower.click());
		assert.deepEqual(elements.map((el) => el.getAttribute('value')), ['11', '11']);
		flushSync(() => raise.click());
		assert.deepEqual(elements.map((el) => el.getAttribute('value')), ['11', '11']);
		assert.equal(elements[0].value, 11);
	}
});
