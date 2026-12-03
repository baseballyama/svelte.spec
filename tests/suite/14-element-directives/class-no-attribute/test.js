import { defineTest } from '#harness';

const classes = (root, selector) => [...root.querySelectorAll(selector)].map((el) => [...el.classList].sort().join(' '));
// the sixth div has a base containing white space, for which a class attribute of white space only is implementation-defined (Annex E): only its class list is checked
const has = (root) => [...root.querySelectorAll('div')].slice(0, 5).map((el) => el.hasAttribute('class'));
const parse = (html) => {
	const template = document.createElement('template');
	template.innerHTML = html;
	return template.content;
};
const expected_classes = ['', 'a', '', '', '', ''];
const expected_has = [false, true, false, false, false];

export default defineTest({
	spec: ["class.no-attribute","class.server"],
	description: "After mounting, an element with class: directives has no class attribute when its class set is empty, with or without a class attribute",
	kind: 'runtime',
	test({ target, assert }) {
		assert.deepEqual(classes(target, 'div'), expected_classes);
		assert.deepEqual(has(target), expected_has);
	},
	testServer({ html, assert }) {
		const root = parse(html);
		assert.deepEqual(classes(root, 'div'), expected_classes);
		assert.deepEqual(has(root), expected_has);
	}
});
