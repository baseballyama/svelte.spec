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
	spec: ["style.absent"],
	description: "undefined, null and the empty String do not set the property, and remove it on update",
	kind: 'runtime',
	test({ target, assert, flushSync }) {
		assert.deepEqual(styles(target, 'p'), [["color: red"]]);
		const button = target.querySelector('button');
		for (let i = 0; i < 3; i++) {
			button.click();
			flushSync();
			assert.deepEqual(styles(target, 'p'), [[]]);
		}
		button.click();
		flushSync();
		assert.deepEqual(styles(target, 'p'), [['color: red']]);
	},
	testServer({ html, assert }) {
		assert.deepEqual(styles(parse(html), 'p'), [["color: red"]]);
	}
});
