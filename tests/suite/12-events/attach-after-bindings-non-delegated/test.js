import { defineTest } from '#harness';

export default defineTest({
	spec: ["event.attach.after-bindings"],
	description: "ontoggle runs after bind:open has updated the bound state (reference defect: the handler runs first)",
	kind: 'runtime',
	compileOptions: { runes: true },
	modes: ['client', 'hydrate'],
	test({ target, assert, logs, window }) {
		const details = target.querySelector('details');
		details.open = true;
		details.dispatchEvent(new window.Event('toggle'));
		assert.deepEqual(logs, [['ontoggle', true]]);
	}
});
