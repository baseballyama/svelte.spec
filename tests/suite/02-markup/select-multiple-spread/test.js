import { defineTest } from '#harness';

export default defineTest({
	spec: ['html.select.multiple-value', 'html.select.spread'],
	description: 'A value property of a spread attribute of a multiple select that is an array selects the options it includes, initially and after the spread object changes (legacy mode, spread in a child component)',
	kind: 'runtime',
	test: ({ target, assert, flushSync }) => {
		const [b, c] = target.querySelectorAll('button');
		const options = target.querySelectorAll('option');
		assert.deepEqual([...options].map((o) => o.selected), [true, false]);
		b.click();
		flushSync();
		assert.deepEqual([...options].map((o) => o.selected), [false, true]);
		c.click();
		flushSync();
		assert.deepEqual([...options].map((o) => o.selected), [true, true]);
	}
});
