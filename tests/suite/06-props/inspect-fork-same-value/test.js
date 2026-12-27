import { defineTest } from '#harness';

export default defineTest({
	spec: ['inspect.unchanged', 'inspect.fork'],
	description: 'Committing a fork calls no callback when the state already has the value written in the fork, here because another fork wrote it (no server mode: the test clicks a button)',
	kind: 'runtime',
	modes: ['client', 'hydrate'],
	compileOptions: { dev: true, experimental: { async: true } },

	async test({ target, assert, tick, logs }) {
		target.querySelector('button').click();
		await tick();
		await tick();
		assert.equal(target.querySelector('p').textContent, '1');
		assert.deepEqual(logs, [['init', 0], ['update', 1]]);
	}
});
