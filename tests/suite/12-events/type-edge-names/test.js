import { defineTest } from '#harness';

export default defineTest({
	spec: ['event.attr.type'],
	description: 'The event type is the remainder of the name unchanged, including non-ASCII letters, digits, underscores, hyphens and upper-case letters',
	kind: 'runtime',
	compileOptions: { runes: true },
	html: '<div></div>',
	test({ target, assert, logs, window }) {
		const [div] = target.querySelectorAll('div');
		for (const type of ['ümlaut', 'umlaut', '1', '_x', 'x', '-', 'CLICK', 'click']) {
			div.dispatchEvent(new window.Event(type, { bubbles: true }));
		}
		assert.deepEqual(logs, ['ümlaut', '1', '_x', '-', 'CLICK']);
	}
});
