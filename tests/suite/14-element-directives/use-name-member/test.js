import { defineTest } from '#harness';

export default defineTest({
	spec: ["use.name.member"],
	description: "A dotted action name applies the property of the object named by the first part, called as a method of that object",
	kind: 'runtime',
	html: '<p>marked 1</p>',
	ssrHtml: '<p></p>',
	test({ assert, logs }) {
		assert.deepEqual(logs, [true]);
	}
});
