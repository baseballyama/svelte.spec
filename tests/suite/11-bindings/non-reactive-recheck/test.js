import { defineTest } from '#harness';

export default defineTest({
	spec: ['bind.dev.non-reactive'],
	description: 'The non-reactive check is made again when the object of the binding expression changes: no warning while it is a state proxy, one warning after it is replaced by a plain object (dev only; the warning is a client diagnostic)',
	kind: 'runtime',
	modes: ['client', 'hydrate'],
	compileOptions: { dev: true },
	runtimeWarnings: ['binding_property_non_reactive'],

	test({ target, assert, flushSync, warnings }) {
		const [input] = target.querySelectorAll('input');
		const [button] = target.querySelectorAll('button');
		assert.deepEqual([...warnings], []);
		button.click();
		flushSync();
		assert.equal(input.value, 'y');
		assert.deepEqual([...warnings], ['binding_property_non_reactive']);
	}
});
