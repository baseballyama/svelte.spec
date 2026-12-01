import { defineTest } from '#harness';

export default defineTest({
	spec: ['bind.checked.form-reset', 'bind.group.form-reset'],
	description: 'An input with both bind:checked and bind:group runs both reset handlers on a form reset: checked takes defaultChecked and the group takes a new empty array (client and hydrate: form reset is a client behavior)',
	kind: 'runtime',
	modes: ['client', 'hydrate'],

	async test({ target, assert, flushSync }) {
		const [form] = target.querySelectorAll('form');
		const [output] = target.querySelectorAll('output');
		assert.equal(output.textContent, '[true,["x"]]');
		form.reset();
		await Promise.resolve();
		await Promise.resolve();
		flushSync();
		assert.equal(output.textContent, '[false,[]]');
	}
});
