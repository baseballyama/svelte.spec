import { defineTest } from '#harness';

export default defineTest({
	spec: ['reactivity.inv.error-containment', 'sec-updatereaction'],
	description: 'An effect whose run reads a source, writes it and then throws is not scheduled by its own write (step 8 of UpdateReaction), even though a boundary handled the exception and the effect, under an $effect.root, survives; it runs again when a dependency changes after the run',
	kind: 'runtime',
	modes: ['client', 'hydrate'],
	test({ target, assert, flushSync, logs }) {
		const [button] = target.querySelectorAll('button');
		const [output] = target.querySelectorAll('output');
		button.click();
		flushSync();
		flushSync();
		assert.deepEqual(logs, ['run 1 0', 'handled boom']);
		assert.htmlEqual(output.innerHTML, '1');
		button.click();
		flushSync();
		assert.deepEqual(logs, ['run 1 0', 'handled boom', 'run 2 1']);
	}
});
