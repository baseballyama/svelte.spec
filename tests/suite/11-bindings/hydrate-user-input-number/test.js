import { defineTest } from '#harness';

export default defineTest({
	spec: ['bind.hydrate.user-input', 'bind.value.number'],
	description: 'During hydration a number input changed by the user before hydration keeps its value, and the binding assigns it converted to a number (hydrate only: the change must happen between server rendering and hydration; from the Svelte test hydrate-modified-input-numeric)',
	kind: 'runtime',
	modes: ['hydrate'],

	test({ target, assert, flushSync }) {
		flushSync();
		const [input] = target.querySelectorAll('input');
		const [output] = target.querySelectorAll('output');
		assert.equal(input.value, '1');
		assert.equal(output.textContent, '1 (number)');
	}
});
