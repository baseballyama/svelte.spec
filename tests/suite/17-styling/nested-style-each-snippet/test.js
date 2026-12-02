import { defineTest } from '#harness';

export default defineTest({
	spec: ["css.nested-style.lifecycle","css.nested-style.raw-text"],
	description: "Nested style elements in a snippet rendered in each items contain the literal text, and apply only while their item exists",
	kind: 'runtime',

	test({ target, assert, window, document, flushSync, tick, mode }) {
		const cs = (/** @type {Element} */ el) => window.getComputedStyle(el);
		const [red, blue] = target.querySelectorAll('p');
		const [add, remove] = target.querySelectorAll('button');
		const styles = target.querySelectorAll('style');
		assert.equal(styles.length, 1);
		assert.equal(styles[0].textContent, '.{c} { color: {c}; }');
		assert.notEqual(cs(red).color, 'rgb(255, 0, 0)');
		add.click();
		flushSync();
		assert.equal(target.querySelectorAll('style').length, 2);
		remove.click();
		flushSync();
		assert.equal(target.querySelectorAll('style').length, 1);
	}
});
