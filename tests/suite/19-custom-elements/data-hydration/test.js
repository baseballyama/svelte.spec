import { defineTest } from '#harness';

export default defineTest({
	spec: ["ce.data.hydration"],
	description: "When hydrating, the setter of a defined custom element is called with the client value although the server rendered the attribute (hydrate only: the requirement is specific to hydration)",
	kind: 'runtime',
	modes: ['hydrate'],

	async test({ assert, flushSync, logs, target, mode }) {
		const el = target.querySelector('ce-t-data-hydration');
		assert.deepEqual(el.calls, [5]);
		assert.equal(typeof el.calls[0], 'number');
	}
});
