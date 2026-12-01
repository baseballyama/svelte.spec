import { defineTest } from '#harness';

export default defineTest({
	spec: ["event.attach.before-actions"],
	description: "Event attribute handlers are attached before actions and attachments run",
	kind: 'runtime',
	compileOptions: { runes: true },
	modes: ['client', 'hydrate'],
	test({ assert, logs }) {
		assert.deepEqual(logs, ['focus', 'ping']);
	}
});
