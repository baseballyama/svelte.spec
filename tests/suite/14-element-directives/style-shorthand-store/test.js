import { defineTest } from '#harness';

// the declarations of the inline style of every element matching selector, as sorted 'name: value[ !important]' strings
const styles = (root, selector) =>
	[...root.querySelectorAll(selector)].map((el) =>
		[...el.style]
			.map((name) => `${name}: ${el.style.getPropertyValue(name)}${el.style.getPropertyPriority(name) ? ' !important' : ''}`)
			.sort()
	);

export default defineTest({
	spec: ["style.shorthand"],
	description: "A shorthand style: directive whose name is a store subscription reads the store and converts its value with StyleDirectiveString; the CSS name is `$color` (client mode only: server rendering of this construct is tested by style-shorthand-store-server)",
	kind: 'runtime',
	modes: ['client'],
	test({ target, assert, logs }) {
		// the CSS name is `$color`, which is not a CSS property: the declaration is dropped when parsed, so the value is observed through its conversion to a String (how often it is converted is implementation-defined)
		assert.equal(logs[0], 'subscribe');
		assert.ok(logs.includes('toString'));
		assert.deepEqual(logs.filter((l) => l !== 'toString'), ['subscribe']);
		assert.deepEqual(styles(target, 'p'), [[]]);
	}
});
