import { defineTest } from '#harness';

export default defineTest({
	spec: ["css.nested-style.lifecycle","css.nested-style.raw-text","css.nested-style.as-is"],
	description: "Nested style elements in a snippet rendered in each items contain the literal text ({c} is not an expression), and a valid one applies to the document only while its item exists",
	kind: 'runtime',

	test({ target, assert, window, flushSync }) {
		const color = (/** @type {Element} */ el) => window.getComputedStyle(el).color;
		const [red, blue] = target.querySelectorAll('p');
		const [add, shift, pop] = target.querySelectorAll('button');
		const styles = () => [...target.querySelectorAll('style')].map((s) => s.textContent);
		assert.deepEqual(styles(), ['.{c} { color: {c}; }']);
		assert.notEqual(color(red), 'rgb(255, 0, 0)');
		assert.notEqual(color(blue), 'rgb(0, 0, 255)');
		add.click();
		flushSync();
		assert.deepEqual(styles(), ['.{c} { color: {c}; }', '.{c} { color: {c}; }', '.blue { color: blue; }']);
		assert.equal(color(blue), 'rgb(0, 0, 255)');
		shift.click();
		flushSync();
		assert.deepEqual(styles(), ['.{c} { color: {c}; }', '.blue { color: blue; }']);
		assert.equal(color(blue), 'rgb(0, 0, 255)');
		pop.click();
		flushSync();
		assert.deepEqual(styles(), []);
		assert.notEqual(color(blue), 'rgb(0, 0, 255)');
		add.click();
		flushSync();
		assert.equal(color(blue), 'rgb(0, 0, 255)');
	}
});
