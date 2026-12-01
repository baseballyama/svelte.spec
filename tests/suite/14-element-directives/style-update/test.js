import { defineTest } from '#harness';

// the declarations of the inline style of every element matching selector, as sorted 'name: value[ !important]' strings
const styles = (root, selector) =>
	[...root.querySelectorAll(selector)].map((el) =>
		[...el.style]
			.map((name) => `${name}: ${el.style.getPropertyValue(name)}${el.style.getPropertyPriority(name) ? ' !important' : ''}`)
			.sort()
	);
const parse = (html) => {
	const template = document.createElement('template');
	template.innerHTML = html;
	return template.content;
};

export default defineTest({
	spec: ["style.update","style.hydrate"],
	description: "Changing a directive value updates its property; changing the style attribute recomputes the declarations with the current directive values",
	kind: 'runtime',
	test({ target, assert, flushSync }) {
		assert.deepEqual(styles(target, 'p'), [["color: red","left: 1px"]]);
		const [color, base] = target.querySelectorAll('button');
		color.click();
		flushSync();
		assert.deepEqual(styles(target, 'p'), [['color: green', 'left: 1px']]);
		base.click();
		flushSync();
		assert.deepEqual(styles(target, 'p'), [['color: green', 'top: 2px']]);
		color.click();
		flushSync();
		assert.deepEqual(styles(target, 'p'), [['color: red', 'top: 2px']]);
	},
	testServer({ html, assert }) {
		assert.deepEqual(styles(parse(html), 'p'), [["color: red","left: 1px"]]);
	}
});
