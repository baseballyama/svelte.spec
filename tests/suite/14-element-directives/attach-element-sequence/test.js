import { defineTest } from '#harness';

export default defineTest({
	spec: ["attach.element.sequence"],
	description: "On an element, an unparenthesized sequence expression as attachment expression is allowed and its last operand is the attachment",
	kind: 'runtime',
	html: '<div></div>',
	test({ assert, logs }) {
		assert.deepEqual(logs, ['side', ['attached', 'DIV']]);
	}
});
