import { defineTest } from '#harness';

export default defineTest({
	spec: ["event.attr.type","event.attr.case-sensitive"],
	description: "onClick listens to Click, not click; onmy-event listens to my-event",
	kind: 'runtime',
	compileOptions: { runes: true },
	html: '<div></div>',
	test({ target, assert, logs, window }) {
		const [div] = target.querySelectorAll('div');
		div.dispatchEvent(new window.Event('click', { bubbles: true }));
		div.dispatchEvent(new window.Event('Click', { bubbles: true }));
		div.dispatchEvent(new window.Event('my-event'));
		div.dispatchEvent(new window.Event('myevent'));
		assert.deepEqual(logs, ['Click', 'my-event']);
	}
});
