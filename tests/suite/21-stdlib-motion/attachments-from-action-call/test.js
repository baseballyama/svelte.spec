import { defineTest } from '#harness';

export default defineTest({
	spec: ["lib.attachments.from-action.call"],
	description: "fromAction(action, fn) calls action once with the element and fn() (or undefined without fn)",
	html: "<div></div><span></span>",
	kind: "runtime",
	test({ assert, logs }) {
		assert.deepEqual(logs, [
			[2, 'DIV', 'arg'],
			[2, 'SPAN', undefined]
		]);
	},
});
