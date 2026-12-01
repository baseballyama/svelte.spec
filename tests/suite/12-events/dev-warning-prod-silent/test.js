import { defineTest } from '#harness';

export default defineTest({
	spec: ["event.handler.dev-warning"],
	description: "In production mode, the same handler emits no warning",
	kind: 'runtime',
	compileOptions: { runes: true },
	runtimeWarnings: [],
	test({ target, assert }) {
		target.querySelector('button').click();
		assert.ok(true);
	}
});
