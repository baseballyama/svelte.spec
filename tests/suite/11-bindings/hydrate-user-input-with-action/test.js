import { defineTest } from '#harness';

export default defineTest({
	spec: ['bind.hydrate.user-input'],
	description: "What the user entered in a server-rendered input before hydration is kept and assigned to the bound value also when the element has a use: directive (hydrate only)",
	kind: 'runtime',
	modes: ['hydrate'],

	async test({ target, tick, assert }) {
		await tick();
		const [text, checkbox] = target.querySelectorAll('input');
		const [output] = target.querySelectorAll('output');
		assert.equal(text.value, 'typed');
		assert.equal(checkbox.checked, true);
		assert.equal(output.textContent, 'typed true');
	}
});
