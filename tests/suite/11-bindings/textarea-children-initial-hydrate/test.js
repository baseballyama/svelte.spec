import { defineTest } from '#harness';

export default defineTest({
	spec: ['bind.value.textarea', 'bind.hydrate.textarea-children'],
	description: 'After hydration, a bound textarea whose bound value is nullish has the server-rendered children as value and the binding takes it, as after a client mount',
	kind: 'runtime',
	modes: ['hydrate'],

	test({ target, assert }) {
		const [a, b] = target.querySelectorAll('textarea');
		const [output] = target.querySelectorAll('output');
		assert.equal(a.value, 'child');
		assert.equal(b.value, 'bound');
		assert.equal(output.textContent, 'child bound');
	}
});
