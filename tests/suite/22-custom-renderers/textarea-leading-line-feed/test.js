import { defineTest } from '#harness';
import { serialize } from './renderer.js';

export default defineTest({
	spec: ['renderer.static.textarea', 'markup.whitespace.pre-newline'],
	description:
		'The line feed that starts the content of a textarea is not part of its children in a custom renderer, also when it is followed by an expression tag',
	kind: 'runtime',
	modes: ['client'],
	compileOptions: { runes: true, experimental: { customRenderer: true } },
	test({ target, assert }) {
		const text = [...target.querySelectorAll('custom-root')].map((el) => serialize(el.__root)).join('');
		assert.equal(text, '<textarea value="a">b v</textarea><textarea>c</textarea><textarea>v</textarea>');
	}
});
