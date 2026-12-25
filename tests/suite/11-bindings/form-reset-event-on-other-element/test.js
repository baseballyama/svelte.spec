import { defineTest } from '#harness';

export default defineTest({
	spec: ['bind.value.form-reset'],
	description: 'A bubbling reset event dispatched to an element that is not a form is ignored by the bindings, and no error is thrown',
	kind: 'runtime',
	modes: ['client', 'hydrate'],

	async test({ target, assert, window, flushSync }) {
		const div = target.querySelector('div');
		div.dispatchEvent(new window.Event('reset', { bubbles: true }));
		await new Promise((resolve) => setTimeout(resolve, 0));
		flushSync();
		assert.equal(target.querySelector('input').value, 'hello');
		assert.equal(div.textContent, 'hello');
	}
});
