import { defineTest } from '#harness';

export default defineTest({
	spec: ["event.attr.empty-type"],
	description: "The attribute named on listens to the event type that is the empty string",
	kind: 'runtime',
	compileOptions: { runes: true },
	test({ target, assert, logs, window }) {
		const [span] = target.querySelectorAll('span');
		span.dispatchEvent(new window.Event('', { bubbles: true }));
		span.dispatchEvent(new window.Event('capture', { bubbles: true }));
		assert.deepEqual(logs, [['empty capture', 1], 'empty']);
	}
});
