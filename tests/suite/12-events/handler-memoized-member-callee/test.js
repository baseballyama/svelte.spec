import { defineTest } from '#harness';

export default defineTest({
	spec: ['event.handler.memoized'],
	description: 'A handler expression that calls a $state function (and reads a member of the result) or a method of a $derived object is not evaluated before the first event; after the callee changes, the value for the new callee is used (ported from runtime-runes/dynamic-event-handler and dynamic-hof-delegated-event)',
	kind: 'runtime',
	compileOptions: { runes: true },
	test({ target, assert, logs, flushSync }) {
		const [tama, member, change] = target.querySelectorAll('button');
		assert.deepEqual(logs, []);
		tama.click();
		member.click();
		change.click();
		flushSync();
		tama.click();
		member.click();
		const handled = logs.filter((l) => typeof l === 'string');
		assert.deepEqual(handled, ['hello tama', 'Ax', 'bye tama', 'Bx']);
		assert.deepEqual(logs.at(-3), ['create bye', 'tama']);
	}
});
