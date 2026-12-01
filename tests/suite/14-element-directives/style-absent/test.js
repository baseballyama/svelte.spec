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
	description: "undefined, null and the empty String do not set the property, and remove it on update; 0 is not absent",
	kind: 'runtime',
	test({ target, assert, flushSync }) {
		assert.deepEqual(styles(target, 'p'), [["color: red"]]);
		assert.deepEqual(styles(target, 'div'), [["opacity: 0"]]);
		const [button, toggle] = target.querySelectorAll('button');
		toggle.click();
		flushSync();
		assert.deepEqual(styles(target, 'div'), [["opacity: 1"]]);
		toggle.click();
		flushSync();
		assert.deepEqual(styles(target, 'div'), [["opacity: 0"]]);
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
		assert.deepEqual(styles(parse(html), 'div'), [["opacity: 0"]]);
	}
});
