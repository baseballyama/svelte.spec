import { defineTest } from '#harness';

export default defineTest({
	spec: ['reactivity.error.effect-no-boundary'],
	description: 'An exception thrown by an effect with no error boundary around it propagates out of the flush (here flushSync)',
	kind: 'runtime',
	modes: ['client', 'hydrate'],
	test({ target, assert, flushSync }) {
		target.querySelector('button').click();
		assert.throws(() => flushSync(), /effect failed/);
	}
});
