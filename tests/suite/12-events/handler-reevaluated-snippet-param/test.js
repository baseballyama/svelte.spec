import { defineTest } from '#harness';

export default defineTest({
	spec: ['event.handler.reevaluated'],
	description: 'A handler expression that is a snippet parameter uses the current argument after the state passed to the snippet changes',
	kind: 'runtime',
	compileOptions: { runes: true },
	test({ target, assert, logs, flushSync, window }) {
		const fire = () => {
			target.querySelector('.s').click();
			target.querySelector('p').dispatchEvent(new window.Event('ping'));
		};
		fire();
		target.querySelector('.change').click();
		flushSync();
		fire();
		assert.deepEqual(logs, ['first', 'first', 'second', 'second']);
	}
});
