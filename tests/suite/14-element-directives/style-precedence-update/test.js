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
	spec: ['style.precedence', 'style.update', 'style.text-value'],
	description: 'style: directives with static, interpolated and dynamic values keep precedence over the style attribute after the style attribute changes',
	kind: 'runtime',
	test({ target, assert, flushSync }) {
		const initial = ['background-color: green', 'border-top-color: green', 'color: red', 'font-size: 32px'];
		assert.deepEqual(styles(target, 'p'), [initial]);
		target.querySelector('button').click();
		flushSync();
		assert.deepEqual(styles(target, 'p'), [[...initial, 'margin-top: 1px'].sort()]);
	},
	testServer({ html, assert }) {
		assert.deepEqual(styles(parse(html), 'p'), [['background-color: green', 'border-top-color: green', 'color: red', 'font-size: 32px']]);
	}
});
