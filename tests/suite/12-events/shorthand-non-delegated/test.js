import { defineTest } from '#harness';

export default defineTest({
	spec: ['event.attr.shorthand', 'event.attr.capture'],
	description: 'The shorthand form works for a non-delegated type and for a capture-suffixed name',
	kind: 'runtime',
	compileOptions: { runes: true },
	html: '<div><p></p></div>',
	test({ target, assert, logs, window }) {
		const p = target.querySelector('p');
		p.dispatchEvent(new window.Event('ping'));
		p.click();
		assert.deepEqual(logs, [['ping', 2], ['click capture', 1]]);
	}
});
