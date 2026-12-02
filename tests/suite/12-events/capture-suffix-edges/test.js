import { defineTest } from '#harness';

export default defineTest({
	spec: ['event.attr.capture', 'event.attr.type'],
	description: 'Only the last capture suffix is removed (onclickcapturecapture listens to clickcapture in the capture phase); capture elsewhere in the name is part of the type; the suffix works for non-delegated types',
	kind: 'runtime',
	compileOptions: { runes: true },
	test({ target, assert, logs, window }) {
		const [span] = target.querySelectorAll('span');
		span.dispatchEvent(new window.Event('clickcapture', { bubbles: true }));
		span.dispatchEvent(new window.Event('click', { bubbles: true }));
		span.dispatchEvent(new window.Event('capturex', { bubbles: true }));
		span.dispatchEvent(new window.Event('ping', { bubbles: true }));
		assert.deepEqual(logs, [
			['clickcapture capture', 1],
			['capturex', 3],
			['ping capture', 1],
			['ping bubble', 3]
		]);
	}
});
