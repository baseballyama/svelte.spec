import { defineTest } from '#harness';

const classes = (root, selector) => [...root.querySelectorAll(selector)].map((el) => [...el.classList].sort().join(' '));
const parse = (html) => {
	const template = document.createElement('template');
	template.innerHTML = html;
	return template.content;
};

export default defineTest({
	spec: ["class.name.verbatim"],
	description: "The class name is used verbatim: case is preserved and code points such as : - . [ ] % are part of it; character references are not decoded, and the name is escaped in server output",
	kind: 'runtime',
	test({ target, assert, flushSync }) {
		assert.deepEqual(classes(target, 'div'), ["Foo a&amp;b a.b sm:flex w-1 w-[50%] x<y"]);
	},
	testServer({ html, assert }) {
		assert.deepEqual(classes(parse(html), 'div'), ["Foo a&amp;b a.b sm:flex w-1 w-[50%] x<y"]);
	}
});
