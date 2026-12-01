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
	spec: ["style.spread"],
	description: "With spread attributes the style of the merged object is the base and style: directives apply on top of it, also after updates",
	kind: 'runtime',
	test({ target, assert, flushSync }) {
		assert.deepEqual(styles(target, 'p'), [["color: red","left: 1px"]]);
		const [toggle, change] = target.querySelectorAll('button');
		toggle.click();
		flushSync();
		assert.deepEqual(styles(target, 'p'), [['left: 1px']]);
		change.click();
		flushSync();
		assert.deepEqual(styles(target, 'p'), [['top: 2px']]);
		toggle.click();
		flushSync();
		assert.deepEqual(styles(target, 'p'), [['color: red', 'top: 2px']]);
	},
	testServer({ html, assert }) {
		assert.deepEqual(styles(parse(html), 'p'), [["color: red","left: 1px"]]);
	}
});
