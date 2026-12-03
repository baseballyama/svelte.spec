import { defineTest } from '#harness';

const later = () => new Promise((r) => setTimeout(r, 0));

export default defineTest({
	spec: ['html.select.value-update'],
	description: 'The selection follows a change of the value attribute when it is applied, with the options unchanged (a to b, then to a value without option); and it follows a change of the options alone (an option with the value added, then removed) while the value (an expression) stays the same. (For a text-only value, re-selection after an option change is implementation-defined.)',
	kind: 'runtime',
	compileOptions: { runes: true },
	test: async ({ target, assert, flushSync }) => {
		const [b, c, o, f, r] = target.querySelectorAll('button');
		const [select, other] = target.querySelectorAll('select');
		assert.equal(select.value, 'a');
		b.click();
		flushSync();
		assert.equal(select.value, 'b');
		assert.equal(select.selectedIndex, 1);
		c.click();
		flushSync();
		assert.equal(select.selectedIndex, -1);
		o.click();
		flushSync();
		await later();
		assert.equal(select.value, 'c');

		assert.equal(other.selectedIndex, -1);
		f.click();
		flushSync();
		await later();
		assert.equal(other.value, 'c');
		assert.equal(other.selectedIndex, 2);
		r.click();
		flushSync();
		await later();
		assert.equal(other.selectedIndex, -1);
	}
});
