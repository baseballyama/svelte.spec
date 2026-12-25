import { defineTest } from '#harness';

const classes = (root, selector) => [...root.querySelectorAll(selector)].map((el) => [...el.classList].sort().join(' '));
const parse = (html) => {
	const template = document.createElement('template');
	template.innerHTML = html;
	return template.content;
};

const expected = ["a,b x","a b x","a b x"];

export default defineTest({
	spec: ["class.set","class.update","class.spread","class.server","attr.class.quoted-expression"],
	description: "The base of the class: directives is the class String of the element: an array in a quoted class value is converted to a String without Clsx, and with Clsx when it is not quoted and on an element with spread attributes",
	kind: 'runtime',
	test({ target, assert, flushSync }) {
		assert.deepEqual(classes(target, 'p'), expected);
		target.querySelector('button').click();
		flushSync();
		assert.deepEqual(classes(target, 'p'), ['c,d x', 'c d x', 'c d x']);
	},
	testServer({ html, assert }) {
		assert.deepEqual(classes(parse(html), 'p'), expected);
	}
});
