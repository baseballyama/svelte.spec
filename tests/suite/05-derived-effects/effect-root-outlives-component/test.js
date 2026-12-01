import { defineTest } from '#harness';

export default defineTest({
	spec: ["effect.root.independent"],
	description: "Effects inside an $effect.root created by a component are not destroyed when the component is destroyed",
	kind: 'runtime',
	modes: ['client', 'hydrate'],
	test({ assert, target, logs, flushSync }) {
		const [inc, hide, stopButton] = target.querySelectorAll('button');
		hide.click();
		flushSync();
		inc.click();
		flushSync();
		stopButton.click();
		inc.click();
		flushSync();
		assert.deepEqual(logs, ['root effect 0', 'root effect 1', 'teardown']);
	}
});
