import { defineTest } from '#harness';

export default defineTest({
	spec: ['reactivity.inv.no-spurious-reruns', 'reactivity.inv.equality-cutoff', 'reactivity.derived.maybe-dirty-check'],
	description: 'While another batch is pending, an effect that writes a dependency of a derived it read does not run again when the value of the derived stays equal',
	kind: 'runtime',
	modes: ['client', 'hydrate'],
	compileOptions: { experimental: { async: true } },

	async test({ assert, target, tick, logs }) {
		await tick();
		await tick();
		assert.deepEqual(logs, ['effect']);

		const [wait, kick] = target.querySelectorAll('button');
		kick.click();
		await tick();
		assert.deepEqual(logs, ['effect', 'effect']);

		wait.click();
		await tick();
		kick.click();
		await tick();
		assert.deepEqual(logs, ['effect', 'effect', 'effect']);
	}
});
