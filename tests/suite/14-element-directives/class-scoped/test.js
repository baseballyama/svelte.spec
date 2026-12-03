import { defineTest } from '#harness';

const classes = (root, selector) => [...root.querySelectorAll(selector)].map((el) => [...el.classList].sort().join(' '));
const parse = (html) => {
	const template = document.createElement('template');
	template.innerHTML = html;
	return template.content;
};

export default defineTest({
	spec: ["class.set"],
	description: "class: directives combine with the scoping class of scoped styles",
	kind: 'runtime',
	test({ target, assert, flushSync }) {
		const div = target.querySelector('div');
		assert.ok(div.classList.contains('active'));
		const scoping = [...div.classList].filter((c) => c !== 'active');
		assert.equal(scoping.length, 1);
		target.querySelector('button').click();
		flushSync();
		assert.deepEqual([...div.classList], scoping);
	},
	testServer({ html, assert }) {
		const div = parse(html).querySelector('div');
		assert.ok(div.classList.contains('active'));
		assert.equal([...div.classList].filter((c) => c !== 'active').length, 1);
	}
});
