import { defineTest } from '#harness';

export default defineTest({
	spec: ['legacy.api.v4.mount-on', 'legacy.on.mount-events'],
	description:
		'$on of an instance returned by mount adds a listener also for an event type for which the events option of mount has a function (expected failure: the reference throws a TypeError; client only: mount)',
	kind: 'runtime',
	modes: ['client'],
	compileOptions: { compatibility: { componentApi: 4 } },
	test({ assert, logs }) {
		assert.deepEqual(logs, ['option', '$on']);
	}
});
