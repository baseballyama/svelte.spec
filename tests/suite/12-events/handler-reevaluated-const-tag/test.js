import { defineTest } from '#harness';

export default defineTest({
	spec: ['event.handler.reevaluated', 'event.handler.function'],
	description: 'A handler that reads a destructured {@const} declaration, directly or through an arrow function, calls the current value after the state it is derived from changes (ported from runtime-runes/destructure-derived-event)',
	kind: 'runtime',
	compileOptions: { runes: true },
	test({ target, assert, logs, flushSync }) {
		target.querySelector('.arrow').click();
		target.querySelector('.direct').click();
		target.querySelector('.change').click();
		flushSync();
		target.querySelector('.arrow').click();
		target.querySelector('.direct').click();
		assert.deepEqual(logs, ['first', 'first', 'second', 'second']);
	}
});
