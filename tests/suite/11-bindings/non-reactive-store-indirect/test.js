import { defineTest } from '#harness';

export default defineTest({
	spec: ['bind.dev.non-reactive', 'bind.runtime.store'],
	description: 'No non-reactive warning for a member of an each item of a store subscription, nor for a member of a prop bound to a store subscription; assignments through them update the store (from the Svelte test each-bind-store-no-warning)',
	kind: 'runtime',
	modes: ['client', 'hydrate'],
	compileOptions: { dev: true, runes: true },
	runtimeWarnings: [],

	test({ target, assert, flushSync }) {
		const each = target.querySelector('input.each');
		const prop = target.querySelector('input.prop');
		const [output] = target.querySelectorAll('output');
		each.value = 'x';
		each.dispatchEvent(new window.Event('input', { bubbles: true }));
		prop.value = 'y';
		prop.dispatchEvent(new window.Event('input', { bubbles: true }));
		flushSync();
		assert.equal(output.textContent, 'x y');
	}
});
