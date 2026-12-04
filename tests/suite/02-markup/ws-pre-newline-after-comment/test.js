import { defineTest } from '#harness';

const parse = (html) => {
	const template = document.createElement('template');
	template.innerHTML = html;
	return template.content;
};

export default defineTest({
	spec: ['markup.whitespace.pre-newline', 'markup.whitespace.server', 'sec-cleanfragmentnodes'],
	description: 'Only the line feed that starts the content of a pre element as written is dropped: after a comment, a second line feed is part of the content',
	kind: 'runtime',
	test({ target, assert, flushSync }) {
		const pre = target.querySelector('pre');
		assert.equal(pre.textContent, '\n1');
		target.querySelector('button').click();
		flushSync();
		assert.equal(pre.textContent, '\n2');
	},
	testServer({ html, assert }) {
		assert.equal(parse(html).querySelector('pre').textContent, '\n1');
	}
});
