import { defineTest } from '#harness';

const classes = (root, selector) => [...root.querySelectorAll(selector)].map((el) => [...el.classList].sort().join(' '));
// the declarations of the inline style of every element matching selector, as sorted 'name: value[ !important]' strings
const styles = (root, selector) =>
	[...root.querySelectorAll(selector)].map((el) =>
		[...el.style]
			.map((name) => `${name}: ${el.style.getPropertyValue(name)}${el.style.getPropertyPriority(name) ? ' !important' : ''}`)
			.sort()
	);

export default defineTest({
	spec: ["class.hydrate", "style.hydrate"],
	description: "When the server rendered other classes or declarations, hydration sets the classes and inline style computed on the client (hydrate mode only: the component computes different values on the server and the client)",
	kind: 'runtime',
	modes: ['hydrate'],
	test({ target, assert, logs }) {
		assert.deepEqual(logs, ['client']);
		assert.deepEqual(classes(target, 'div, p'), ['client x', 'client']);
		assert.deepEqual(styles(target, 'div, p'), [['color: red', 'left: 1px'], ['top: 1px']]);
	}
});
