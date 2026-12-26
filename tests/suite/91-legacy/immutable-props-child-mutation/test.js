import { defineTest } from '#harness';

export default defineTest({
	spec: ['legacy.immutable.props', 'legacy.props.mutation-unbound'],
	description: "In an immutable component, a mutation of a prop that the parent did not bind does not invalidate the prop (client and hydrate: the update is made by the client)",
	kind: 'runtime',
	modes: ['client', 'hydrate'],

	async test({ target, assert, flushSync, logs }) {
		logs.length = 0;
		target.querySelector('button').click();
		flushSync();
		assert.deepEqual(logs, []);
	}
});
