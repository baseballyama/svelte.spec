import { defineTest } from '#harness';

export default defineTest({
	spec: ['markup.whitespace.pre-newline-value', 'hydrate.text.repair'],
	description:
		'A line feed at the start of the value of an expression tag that starts the content of a pre element is part of the content, after mounting, after hydration and after an update (no server mode: whether the server output keeps it for the HTML parser is implementation-defined)',
	kind: 'runtime',
	modes: ['client', 'hydrate'],
	test({ target, assert, flushSync }) {
		const pre = target.querySelector('pre');
		assert.equal(pre?.textContent, '\nx');
		target.querySelector('button')?.click();
		flushSync();
		assert.equal(pre?.textContent, '\ny');
	}
});
