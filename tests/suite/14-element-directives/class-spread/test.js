import { defineTest } from '#harness';

const classes = (root, selector) => [...root.querySelectorAll(selector)].map((el) => [...el.classList].sort().join(' '));
const parse = (html) => {
	const template = document.createElement('template');
	template.innerHTML = html;
	return template.content;
};

export default defineTest({
	spec: ["class.spread"],
	description: "With spread attributes the class of the merged object is the base and class: directives apply on top of it, also after updates",
	kind: 'runtime',
	test({ target, assert, flushSync }) {
		assert.deepEqual(classes(target, 'div'), ["q s"]);
		const [toggle, change] = target.querySelectorAll('button');
		toggle.click();
		flushSync();
		assert.deepEqual(classes(target, 'div'), ['p q']);
		change.click();
		flushSync();
		assert.deepEqual(classes(target, 'div'), ['p q r']);
	},
	testServer({ html, assert }) {
		assert.deepEqual(classes(parse(html), 'div'), ["q s"]);
	}
});
