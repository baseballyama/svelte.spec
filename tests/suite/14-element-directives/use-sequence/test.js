import { defineTest } from '#harness';

export default defineTest({
	spec: ["use.sequence"],
	description: "An unparenthesized sequence expression as parameter passes the value of its last operand",
	kind: 'runtime',
	html: '<div></div>',
	test({ logs, assert }) {
		assert.deepEqual(logs, [['side', 1], ['side', 2], ['param', 2]]);
	}
});
