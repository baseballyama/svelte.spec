import { defineTest } from '#harness';

export default defineTest({
	spec: ['legacy.dispatcher.options'],
	description:
		'For an event type that is the name of a property of Object.prototype, a dispatcher without listeners does not read its options (expected failure: the reference throws a TypeError; client only: createClassComponent)',
	kind: 'runtime',
	modes: ['client'],
	test({ module, assert, window }) {
		const instance = module.create(window.document.createElement('div'));
		assert.equal(instance.send(null), true);
		instance.$destroy();
	}
});
