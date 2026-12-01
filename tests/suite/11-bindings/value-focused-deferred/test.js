import { defineTest } from '#harness';

export default defineTest({
	spec: ['bind.value.focused-deferred'],
	description: 'When updates started by the binding of a focused input are deferred by asynchronous work, committing an earlier batch does not rewrite the input with the older value the user has already typed past (client and hydrate: focus is a client behavior)',
	kind: 'runtime',
	modes: ['client', 'hydrate'],
	compileOptions: { experimental: { async: true } },

	async test({ target, assert, tick, instance }) {
		await tick();
		const [input] = target.querySelectorAll('input');
		const type = (text) => {
			input.value = text;
			input.dispatchEvent(new window.InputEvent('input', { bubbles: true }));
		};

		input.focus();
		type('a');
		await tick();
		type('ab');
		await tick();
		assert.equal(input.value, 'ab');

		instance.resolve_first();
		await tick();
		assert.equal(input.value, 'ab');
		instance.resolve_first();
		await tick();
		assert.equal(input.value, 'ab');
		assert.equal(target.querySelector('p').textContent, 'ab');
	}
});
