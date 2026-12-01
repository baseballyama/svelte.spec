import { defineTest } from '#harness';

export default defineTest({
	spec: ["event.handler.reevaluated"],
	description: "A non-function handler expression is evaluated at each dispatch",
	kind: 'runtime',
	compileOptions: { runes: true },
	test({ target, assert, logs, flushSync }) {
		const [member, state, change] = target.querySelectorAll('button');
		member.click();
		state.click();
		change.click();
		flushSync();
		member.click();
		state.click();
		assert.deepEqual(logs, ['a', 'x', 'b', 'y']);
	}
});
