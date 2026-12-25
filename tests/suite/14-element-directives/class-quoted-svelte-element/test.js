import { defineTest } from '#harness';

const classes = (root, selector) => [...root.querySelectorAll(selector)].map((el) => [...el.classList].sort().join(' '));
const parse = (html) => {
	const template = document.createElement('template');
	template.innerHTML = html;
	return template.content;
};

const expected = ["a b x","a b"];

export default defineTest({
	spec: ["class.svelte-element","class.server","attr.class.server"],
	description: "On svelte:element, whose attributes are applied as with a spread attribute, an array in a quoted class value is converted with Clsx, on the client and in server rendering",
	kind: 'runtime',
	test({ target, assert }) {
		assert.deepEqual(classes(target, 'p'), expected);
	},
	testServer({ html, assert }) {
		assert.deepEqual(classes(parse(html), 'p'), expected);
	}
});
