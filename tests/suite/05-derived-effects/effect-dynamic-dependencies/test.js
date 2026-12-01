import { defineTest } from '#harness';

export default defineTest({
	spec: ["effect.deps.dynamic"],
	description: "An effect depends only on the values it read during its most recent run",
	kind: 'runtime',
	modes: ['client', 'hydrate'],
	test({ assert, target, logs, flushSync }) {
		const [toggle, color] = target.querySelectorAll('button');
		color.click();
		flushSync();
		toggle.click();
		flushSync();
		color.click();
		flushSync();
		toggle.click();
		flushSync();
		assert.deepEqual(logs, ['red', 'red!', 'none', 'red!!']);
	}
});
