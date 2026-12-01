import { defineTest } from '#harness';

export default defineTest({
	spec: ["event.attach.after-bindings"],
	description: "oninput runs after bind:value has updated the bound state",
	kind: 'runtime',
	compileOptions: { runes: true },
	modes: ['client','hydrate'],
	test({ target, assert, logs, window }) {
		const input = target.querySelector('input');
		input.value = 'a';
		input.dispatchEvent(new window.Event('input', { bubbles: true }));
		assert.deepEqual(logs, [['oninput', 'a']]);
	}
});
