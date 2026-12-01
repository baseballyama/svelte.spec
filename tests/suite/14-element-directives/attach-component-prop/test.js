import { defineTest } from '#harness';

export default defineTest({
	spec: ["attach.component.prop"],
	description: "Each attach tag on a component adds a property with a distinct Symbol key to its props, not listed by Object.keys",
	kind: 'runtime',
	html: '<p></p>',
	test({ assert, logs }) {
		assert.deepEqual(logs, [[['title'], 3, 3, true]]);
	}
});
