import { defineTest } from '#harness';

export default defineTest({
	spec: ['legacy.api.v4.on', 'legacy.dispatcher.dispatch'],
	description:
		'$on adds a listener also for an event type that is the name of a property of Object.prototype (expected failure: the reference throws a TypeError; client only: createClassComponent)',
	kind: 'runtime',
	modes: ['client'],
	test({ module, assert, window }) {
		const instance = module.create(window.document.createElement('div'));
		const details = [];
		instance.$on('constructor', (e) => details.push(e.detail));
		assert.equal(instance.send(), true);
		assert.deepEqual(details, [1]);
		instance.$destroy();
	}
});
