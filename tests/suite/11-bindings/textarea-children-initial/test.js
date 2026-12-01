import { defineTest } from '#harness';

export default defineTest({
	spec: ['bind.value.textarea', 'bind.value.default-value'],
	description: 'The children of a bound textarea give its initial value: a nullish bound value takes it, a non-nullish bound value replaces it (hydration is tested separately by textarea-children-initial-hydrate)',
	kind: 'runtime',
	modes: ['client', 'server'],
	ssrHtml: '<textarea>child</textarea><textarea>bound</textarea><output>undefined bound</output>',

	test({ target, assert }) {
		const [a, b] = target.querySelectorAll('textarea');
		const [output] = target.querySelectorAll('output');
		assert.equal(a.value, 'child');
		assert.equal(b.value, 'bound');
		assert.equal(output.textContent, 'child bound');
	}
});
