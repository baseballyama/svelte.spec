import { defineTest } from '#harness';

export default defineTest({
	spec: ['markup.whitespace.pre-newline', 'markup.whitespace.pre'],
	description: 'Only the first line feed of a pre element is dropped, also when the content contains elements with expression tags, and the content is hydrated and updated',
	kind: 'runtime',
	compileOptions: { runes: true },
	test: ({ target, assert, flushSync }) => {
		const pres = [...target.querySelectorAll('pre')];
		const text = () => pres.map((p) => p.textContent);
		assert.deepEqual(text(), ['static', '\tignored line', '\n\trelevant line', 'n', '\nn', '']);
		target.querySelector('button')?.click();
		flushSync();
		assert.deepEqual(text(), ['static', '\tignored line', '\n\trelevant line', 'm', '\nm', '']);
	}
});
