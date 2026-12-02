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

const check = (assert, root, tag, color) => {
	const els = [...root.querySelectorAll('div, span')];
	assert.deepEqual(els.map((el) => el.nodeName.toLowerCase()), ['div', tag]);
	assert.deepEqual(
		els.map((el) => el.classList.contains('blue')),
		[color === 'blue', color === 'blue']
	);
	assert.deepEqual(styles(root, 'div, span'), [['color: ' + color], ['color: ' + color, 'left: 1px !important']]);
};

export default defineTest({
	spec: ['style.svelte-element', 'style.update', 'class.svelte-element', 'class.update'],
	description: 'class: and style: directives whose values are function calls reading state update on a regular element and on svelte:element, and apply to the new element after the tag of svelte:element changes',
	kind: 'runtime',
	test({ target, assert, flushSync }) {
		const [value, tag, back] = target.querySelectorAll('button');
		check(assert, target, 'div', 'red');
		value.click();
		flushSync();
		check(assert, target, 'div', 'blue');
		tag.click();
		flushSync();
		check(assert, target, 'span', 'blue');
		back.click();
		flushSync();
		check(assert, target, 'span', 'red');
	},
	testServer({ html, assert }) {
		check(assert, parse(html), 'div', 'red');
	}
});
