import { defineTest } from '#harness';

export default defineTest({
	spec: ['bind.select.focused-deferred'],
	description: 'When updates started by the binding of a focused select are deferred by asynchronous work, committing an earlier batch does not change the selection back to the older value (client and hydrate: focus is a client behavior)',
	kind: 'runtime',
	modes: ['client', 'hydrate'],
	compileOptions: { experimental: { async: true } },

	async test({ target, assert, tick, instance }) {
		await tick();
		const [select] = target.querySelectorAll('select');
		const choose = (value) => {
			select.value = value;
			select.dispatchEvent(new window.Event('change', { bubbles: true }));
		};

		select.focus();
		choose('b');
		await tick();
		choose('c');
		await tick();
		assert.equal(select.value, 'c');

		instance.resolve_first();
		await tick();
		assert.equal(select.value, 'c');
		instance.resolve_first();
		await tick();
		assert.equal(select.value, 'c');
		assert.equal(target.querySelector('p').textContent, 'c');
	}
});
