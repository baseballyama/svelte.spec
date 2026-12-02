import { defineTest } from '#harness';

export default defineTest({
	spec: ['inspect.deep', 'inspect.with.update', 'inspect.snapshot'],
	description: 'State reachable from object and array literals passed to $inspect is tracked deeply and snapshotted (ported from runtime-runes/inspect-nested-state; no server mode: the test clicks a button)',
	kind: 'runtime',
	modes: ['client', 'hydrate'],
	compileOptions: { dev: true },

	test({ target, assert, logs }) {
		target.querySelector('button').click();
		assert.deepEqual(logs, [
			['init', '{"x":{"count":0}}', '[{"count":0}]'],
			['update', '{"x":{"count":1}}', '[{"count":1}]']
		]);
	}
});
