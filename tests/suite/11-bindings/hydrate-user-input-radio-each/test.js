import { defineTest } from '#harness';

export default defineTest({
	spec: ['bind.hydrate.group'],
	description: 'During hydration a radio group inside an each block whose checked member was changed by the user keeps it and assigns its group value by the next microtask (hydrate only; from the Svelte test hydrate-modified-input-group)',
	kind: 'runtime',
	modes: ['hydrate'],

	async test({ target, assert, flushSync }) {
		await Promise.resolve();
		flushSync();
		const inputs = [...target.querySelectorAll('input')];
		const [output] = target.querySelectorAll('output');
		assert.deepEqual(inputs.map((i) => i.checked), [false, true, false]);
		assert.equal(output.textContent, '2 number');
	}
});
