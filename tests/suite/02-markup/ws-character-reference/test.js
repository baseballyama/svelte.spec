import { defineTest } from '#harness';

export default defineTest({
	spec: ['markup.whitespace.trim-edges', 'markup.whitespace.collapse-between', 'markup.whitespace.server'],
	description: "White space written as a character reference is trimmed and collapsed like white space written literally, on the client and on the server",
	kind: 'runtime',

	test({ target, assert }) {
		const [first, second] = target.querySelectorAll('p');
		assert.equal(first.textContent, 'Hello,world');
		assert.equal(second.textContent, 'x y');
	},

	testServer({ html, assert }) {
		const text = html.replace(/<!--[^]*?-->/g, '');
		assert.ok(text.includes('<span>Hello,</span><b>world</b>'));
		assert.ok(text.includes('<b>x</b> <i>y</i>'));
	}
});
