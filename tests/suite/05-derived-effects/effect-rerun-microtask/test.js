import { defineTest } from '#harness';

export default defineTest({
	spec: ['effect.timing.microtask'],
	description: 'An effect is not re-run synchronously when a dependency is written; it re-runs in a microtask, before a timer queued before the write fires. Effects only run on the client',
	kind: 'runtime',
	modes: ['client', 'hydrate'],
	async test({ assert, target, logs }) {
		let ranBeforeTimer;
		const timer = new Promise((resolve) =>
			setTimeout(() => {
				ranBeforeTimer = logs.some((entry) => Array.isArray(entry) && entry[1] === 1);
				resolve();
			}, 0)
		);
		target.querySelector('button').click();
		assert.deepEqual(logs, [['effect', 0], 'written']);
		for (let i = 0; i < 5; i++) await Promise.resolve();
		assert.deepEqual(logs, [['effect', 0], 'written', ['effect', 1]]);
		await timer;
		assert.equal(ranBeforeTimer, true);
	}
});
