import { defineTest } from '#harness';

export default defineTest({
	spec: ["ce.data.update"],
	description: "When a dynamic attribute value of a custom element changes, it is applied again (client and hydrate; the server has no registry)",
	kind: 'runtime',
	modes: ['client', 'hydrate'],

	async test({ assert, flushSync, logs, target, mode }) {
		const el = target.querySelector('ce-t-data-update');
		target.querySelector('button').click();
		flushSync();
		assert.deepEqual(el.calls, [0, 1]);
	}
});
