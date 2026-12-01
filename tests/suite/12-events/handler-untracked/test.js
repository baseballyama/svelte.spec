import { defineTest } from '#harness';

export default defineTest({
	spec: ["event.handler.untracked"],
	description: "Signals read by a handler invoked synchronously inside an effect do not become dependencies of the effect",
	kind: 'runtime',
	compileOptions: { runes: true },
	test({ target, assert, logs, flushSync }) {
		const [, add] = target.querySelectorAll('button');
		assert.deepEqual(logs, ['effect', ['click', 0], ['ping', 0]]);
		add.click();
		flushSync();
		assert.deepEqual(logs, ['effect', ['click', 0], ['ping', 0]]);
	}
});
