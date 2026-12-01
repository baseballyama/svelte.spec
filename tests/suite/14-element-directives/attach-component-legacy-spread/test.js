import { defineTest } from '#harness';

export default defineTest({
	spec: ["attach.component.spread"],
	description: "A legacy-mode component that spreads $$restProps or $$props onto an element applies the attachments passed to it",
	kind: 'runtime',
	html: '<button>hide</button><p>x</p><i></i>',
	test({ target, assert, logs, flushSync }) {
		target.querySelector('button').click();
		flushSync();
		assert.deepEqual(logs, [['attach', 'P'], ['attach', 'I'], ['cleanup', 'P'], ['cleanup', 'I']]);
	}
});
