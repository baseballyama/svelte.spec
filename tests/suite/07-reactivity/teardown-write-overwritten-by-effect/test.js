import { defineTest } from '#harness';

export default defineTest({
	spec: ['reactivity.effect.teardown-own-writes', 'reactivity.inv.teardown-view'],
	description: 'A write made by a teardown is visible to the teardowns that run after it, until a user effect writes the same source again: then they see the value that the source had when the user effects started',
	kind: 'runtime',
	modes: ['client', 'hydrate'],
	test({ target, assert, flushSync, logs }) {
		const [plain, overwrite] = target.querySelectorAll('button');
		plain.click();
		flushSync();
		assert.deepEqual(logs.splice(0), ['0 5']);

		overwrite.click();
		flushSync();
		assert.deepEqual(logs, ['1 5']);
	}
});
