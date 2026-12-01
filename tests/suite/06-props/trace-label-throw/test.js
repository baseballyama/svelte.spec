import { defineTest } from '#harness';

export default defineTest({
	spec: ['inspect.trace.label'],
	description: 'The label is evaluated at most once for an invocation that throws and exactly once for one that completes (no server mode: the functions run on interaction)',
	kind: 'runtime',
	modes: ['client', 'hydrate'],
	compileOptions: { dev: true },

	test({ target, assert, logs }) {
		target.querySelector('button').click();
		const relevant = logs.filter((entry) => entry === 'label' || entry === 'caught');
		const caught = relevant.indexOf('caught');
		assert.ok(caught <= 1);
		assert.equal(relevant.slice(caught + 1).filter((e) => e === 'label').length, 1);
	}
});
