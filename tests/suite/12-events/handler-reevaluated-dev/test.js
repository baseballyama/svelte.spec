import { defineTest } from '#harness';

export default defineTest({
	spec: ['event.handler.reevaluated'],
	description: 'Dev mode: a member expression and a $state variable used as handler expressions are evaluated at each dispatch',
	kind: 'runtime',
	compileOptions: { runes: true, dev: true },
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
