import { defineTest } from '#harness';

export default defineTest({
	spec: ["event.attr.capture","event.delegate.capture-first"],
	description: "onclickcapture runs in the capture phase, before delegated and bubble-phase handlers",
	kind: 'runtime',
	compileOptions: { runes: true },
	test({ target, assert, logs }) {
		const [button] = target.querySelectorAll('button');
		button.click();
		assert.deepEqual(logs, [['outer capture', 1], ['target capture', 2], 'target bubble', 'outer bubble']);
	}
});
