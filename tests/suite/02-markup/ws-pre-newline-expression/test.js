import { defineTest } from '#harness';

export default defineTest({
	spec: ['markup.whitespace.pre-newline', 'markup.whitespace.server'],
	description:
		'The line feed that starts the content of a pre element is not part of the content when the text that starts with it continues and is followed by an expression tag',
	kind: 'runtime',
	compileOptions: { runes: true },
	ssrHtml: '<pre>a n</pre><pre>\n\nb n</pre> <button>go</button>',
	test({ target, assert, flushSync }) {
		const text = () => [...target.querySelectorAll('pre')].map((p) => p.textContent);
		assert.deepEqual(text(), ['a n', '\nb n']);
		target.querySelector('button').click();
		flushSync();
		assert.deepEqual(text(), ['a m', '\nb m']);
	}
});
