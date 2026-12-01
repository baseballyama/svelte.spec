import { defineTest } from '#harness';

export default defineTest({
	spec: ['bind.runtime.function', 'bind.value.resync'],
	description: 'A function binding reads through the getter and writes through the setter; after an input event the input shows the getter value once it differs from what was typed',
	kind: 'runtime',
	modes: ['client', 'hydrate'],
	html: '<input /><output>Abc</output>',

	async test({ target, assert, flushSync, tick, logs }) {
		const [input] = target.querySelectorAll('input');
		const [output] = target.querySelectorAll('output');
		assert.equal(input.value, 'Abc');
		assert.ok(logs.includes('get'));
		logs.length = 0;

		input.value = 'xyz';
		input.dispatchEvent(new window.Event('input'));
		assert.deepEqual(logs.filter((l) => l.startsWith('set')), ['set xyz']);
		flushSync();
		assert.equal(output.textContent, 'XYZ');
		await tick();
		assert.equal(input.value, 'XYZ');
	}
});
