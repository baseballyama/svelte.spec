import { defineTest } from '#harness';

export default defineTest({
	spec: ["attach.falsy"],
	description: "Falsy attachment values apply no attachment and throw nothing",
	kind: 'runtime',
	html: '<div></div>',
	test({ assert, logs }) {
		assert.deepEqual(logs, []);
	}
});
