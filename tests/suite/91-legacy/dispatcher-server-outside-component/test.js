import { defineTest } from '#harness';

export default defineTest({
	spec: ['legacy.dispatcher.server', 'legacy.dispatcher.outside'],
	description:
		'createEventDispatcher called without a component context throws on the client, and returns a function that does nothing on the server',
	kind: 'runtime',
	modes: ['client', 'server'],
	level: 'diagnostic',
	test({ module, assert }) {
		assert.throws(() => module.create(), /lifecycle_outside_component/);
	},
	testServer({ module, assert }) {
		const dispatch = module.create();
		assert.equal(typeof dispatch, 'function');
		assert.equal(dispatch('x', 1), undefined);
	}
});
