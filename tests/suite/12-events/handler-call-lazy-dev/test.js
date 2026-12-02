import { defineTest } from '#harness';

export default defineTest({
	spec: ["event.handler.memoized"],
	description: "Dev mode: a handler expression containing a call is not evaluated before the first event, and its new value is used after its dependencies change",
	kind: 'runtime',
	compileOptions: { runes: true, dev: true },
	test({ target, assert, logs, flushSync }) {
		const [button, next] = target.querySelectorAll('button');
		assert.deepEqual(logs, []);
		button.click();
		assert.deepEqual(logs.at(-1), ['handler', 1]);
		assert.deepEqual(logs.filter((l) => l[0] === 'make').at(-1), ['make', 1]);
		next.click();
		flushSync();
		button.click();
		assert.deepEqual(logs.at(-1), ['handler', 2]);
		assert.deepEqual(logs.at(-2), ['make', 2]);
	}
});
