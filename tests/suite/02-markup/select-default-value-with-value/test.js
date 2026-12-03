import { defineTest } from '#harness';

export default defineTest({
	spec: ['html.select.default-value', 'html.select.value'],
	description: 'A select with both value and defaultValue selects the option of value and marks the option of defaultValue with the selected attribute; a defaultValue change on a select without value moves the selected attribute but not the current selection, also when the user has not changed the selection',
	kind: 'runtime',
	compileOptions: { runes: true },
	test: ({ target, assert, flushSync }) => {
		const [withValue, plain] = target.querySelectorAll('select');
		assert.equal(withValue.selectedIndex, 0);
		assert.equal(withValue.options[1].defaultSelected, true);
		assert.equal(withValue.options[0].defaultSelected, false);
		assert.equal(plain.value, 'b');
		target.querySelector('button')?.click();
		flushSync();
		assert.equal(plain.value, 'b');
		assert.deepEqual([...plain.options].map((o) => o.defaultSelected), [false, false, true]);
	}
});
