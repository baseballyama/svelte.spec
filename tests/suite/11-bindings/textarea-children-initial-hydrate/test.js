import { defineTest } from '#harness';

export default defineTest({
	spec: ['bind.value.textarea', 'bind.hydrate.textarea-children'],
	description: 'After hydration, a bound textarea whose bound value is nullish has the server-rendered children as value and the binding takes it, as after a client mount (hydrate only: the client and server parts are tested by textarea-children-initial; proposed expected failure: the reference removes the server-rendered child text before setting up the binding, so the value is empty and the bound value stays undefined)',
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
