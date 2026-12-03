import { defineTest } from '#harness';

/** @param {HTMLSelectElement} s */
const defaults = (s) => [...s.options].map((o) => o.defaultSelected);

export default defineTest({
	spec: ['html.select.default-value', 'html.select.value'],
	description: 'defaultValue of a select: with value={null} nothing is selected and a change of the default moves only the selected attributes; a default whose option is created later selects it; a change of the default does not move a selection made by the user, which also survives an option being added',
	kind: 'runtime',
	compileOptions: { runes: true },
	test: async ({ target, assert, flushSync }) => {
		const [nothing, late, touched] = target.querySelectorAll('select');
		const [change_default, load, add] = target.querySelectorAll('button');
		assert.equal(nothing.selectedIndex, -1);
		assert.deepEqual(defaults(nothing), [false, true]);
		assert.equal(late.selectedIndex, -1);
		assert.equal(touched.value, 'b');

		touched.options[2].selected = true;
		touched.dispatchEvent(new Event('change', { bubbles: true }));

		change_default.click();
		flushSync();
		assert.equal(nothing.selectedIndex, -1);
		assert.deepEqual(defaults(nothing), [true, false]);
		assert.equal(touched.value, 'c');
		assert.deepEqual(defaults(touched), [true, false, false]);

		load.click();
		flushSync();
		await Promise.resolve();
		assert.equal(late.value, 'b');
		assert.deepEqual(defaults(late), [false, true, false]);

		add.click();
		flushSync();
		await Promise.resolve();
		assert.equal(touched.value, 'c');
		assert.deepEqual(defaults(touched), [true, false, false, false]);
	}
});
