import { defineTest } from '#harness';

// the declarations of the inline style of every element matching selector, as sorted 'name: value[ !important]' strings
const styles = (root, selector) =>
	[...root.querySelectorAll(selector)].map((el) =>
		[...el.style]
			.map((name) => `${name}: ${el.style.getPropertyValue(name)}${el.style.getPropertyPriority(name) ? " !important" : ""}`)
			.sort()
	);
const parse = (html) => {
	const template = document.createElement("template");
	template.innerHTML = html;
	return template.content;
};

export default defineTest({
	spec: ['style.set', 'style.update', 'style.shorthand'],
	description: 'style: directives in an each block read the each context per item; changing one item updates its element only, and a shorthand directive reading outer state updates every item',
	kind: 'runtime',
	test({ target, assert, flushSync }) {
		assert.deepEqual(styles(target, 'p'), [['color: red', 'width: 1px'], ['color: blue', 'width: 1px']]);
		target.querySelector('button').click();
		flushSync();
		assert.deepEqual(styles(target, 'p'), [['color: red', 'width: 2px'], ['color: green', 'width: 2px']]);
	},
	testServer({ html, assert }) {
		assert.deepEqual(styles(parse(html), 'p'), [['color: red', 'width: 1px'], ['color: blue', 'width: 1px']]);
	}
});
