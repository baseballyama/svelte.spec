import { defineTest } from '#harness';

const classes = (root, selector) => [...root.querySelectorAll(selector)].map((el) => [...el.classList].sort().join(' '));
const parse = (html) => {
	const template = document.createElement('template');
	template.innerHTML = html;
	return template.content;
};

export default defineTest({
	spec: ['class.truthy', 'class.update', 'class.server', 'class.hydrate'],
	description: 'In dev mode class: directives set and update classes as in production mode, on the client, on the server and after hydration',
	kind: 'runtime',
	compileOptions: { dev: true },
	test({ target, assert, flushSync }) {
		assert.deepEqual(classes(target, 'div'), ['base on']);
		target.querySelector('button').click();
		flushSync();
		assert.deepEqual(classes(target, 'div'), ['base off']);
	},
	testServer({ html, assert }) {
		assert.deepEqual(classes(parse(html), 'div'), ['base on']);
	}
});
