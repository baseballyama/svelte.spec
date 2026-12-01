import { defineTest } from '#harness';

export default defineTest({
	spec: ["attach.component.unused"],
	description: "An attachment passed to a component that does not spread it onto an element is not called",
	kind: 'runtime',
	html: '<p>child</p>',
	test({ assert, logs }) {
		assert.deepEqual(logs, []);
	}
});
