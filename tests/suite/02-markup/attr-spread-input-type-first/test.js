import { defineTest } from '#harness';

export default defineTest({
	spec: ['attr.spread.input-type-first'],
	description: 'On an input with a spread attribute, type is applied before value, so a value with line feeds is not sanitized as text even when value comes first in the merged object',
	kind: 'runtime',
	compileOptions: { runes: true },
	test: ({ target, assert, flushSync }) => {
		const [a, b, c] = target.querySelectorAll('input');
		for (const input of [a, b, c]) {
			assert.equal(input.type, 'hidden');
			assert.equal(input.value, 'line1\nline2');
		}
		target.querySelector('button')?.click();
		flushSync();
		assert.equal(c.value, 'a\nb');
	}
});
