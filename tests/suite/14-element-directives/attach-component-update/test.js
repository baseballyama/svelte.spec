import { defineTest } from '#harness';

export default defineTest({
	spec: ["attach.component.update"],
	description: "When the attachment expression of an attach tag on a component changes, the previous attachment is cleaned up and the new one applied to the same element; a falsy value removes it",
	kind: 'runtime',
	html: '<button>b</button><button>none</button><p></p>',
	test({ target, assert, logs, flushSync }) {
		const [b, none] = target.querySelectorAll('button');
		b.click();
		flushSync();
		assert.deepEqual(logs, [['attach a', 'P'], 'cleanup a', ['attach b', 'P']]);
		none.click();
		flushSync();
		assert.deepEqual(logs, [['attach a', 'P'], 'cleanup a', ['attach b', 'P'], 'cleanup b']);
	}
});
