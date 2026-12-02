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
	spec: ['style.important', 'style.update', 'style.server'],
	description: 'A style: directive with the important modifier keeps the important priority after its value changes; one without it has no priority',
	kind: 'runtime',
	test({ target, assert, flushSync }) {
		assert.deepEqual(styles(target, 'h1'), [['background-color: red'], ['background-color: red !important']]);
		target.querySelector('button').click();
		flushSync();
		assert.deepEqual(styles(target, 'h1'), [['background-color: yellow'], ['background-color: yellow !important']]);
	},
	testServer({ html, assert }) {
		assert.deepEqual(styles(parse(html), 'h1'), [['background-color: red'], ['background-color: red !important']]);
	}
});
