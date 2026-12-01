import { defineTest } from '#harness';

export default defineTest({
	spec: ['notation.external.lexical-declaration.type-expression'],
	description: 'A tag starting with type that is an expression statement is an expression tag, not a declaration tag',
	kind: 'runtime',
	compileOptions: { runes: true },
	test({ target, assert }) {
		const [p] = target.querySelectorAll('p');
		assert.htmlEqual(p.innerHTML, '1');
	}
});
