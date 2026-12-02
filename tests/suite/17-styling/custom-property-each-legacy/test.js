import { defineTest } from '#harness';

export default defineTest({
	spec: ["css.custom-property.wrapper","css.custom-property.inherit","css.custom-property.dynamic"],
	description: "In a legacy-mode component, each instance in an each block gets its own wrapper; wrappers are added and removed with the items",
	kind: 'runtime',

	test({ target, assert, window, document, flushSync, tick, mode }) {
		const colors = () => [...target.querySelectorAll('p')].map((p) => window.getComputedStyle(p).color);
		assert.deepEqual(colors(), ['rgb(255, 0, 0)', 'rgb(0, 0, 255)']);
		const [add, remove] = target.querySelectorAll('button');
		add.click();
		flushSync();
		assert.equal(target.querySelectorAll('svelte-css-wrapper').length, 3);
		assert.deepEqual(colors(), ['rgb(255, 0, 0)', 'rgb(0, 0, 255)', 'rgb(0, 128, 0)']);
		remove.click();
		flushSync();
		assert.deepEqual(colors(), ['rgb(0, 0, 255)', 'rgb(0, 128, 0)']);
	}
});
