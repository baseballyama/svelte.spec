import { defineTest } from '#harness';

export default defineTest({
	spec: ['event.spread.other-case', 'event.attr.case-sensitive'],
	description:
		'Function values of spread keys that start with another case of on (OnClick, ONclick, oNping, ONPING) are not event handlers: dispatching click, Click, ping or PING calls none of them, and none is set as an attribute',
	kind: 'runtime',
	compileOptions: { runes: true },
	html: '<div>x</div>',
	test({ target, assert, logs, window }) {
		const div = target.querySelector('div');
		div.click();
		for (const type of ['click', 'Click', 'lick', 'ping', 'PING', 'Ping', 'NPING']) {
			div.dispatchEvent(new window.Event(type, { bubbles: true }));
		}
		assert.deepEqual(logs, []);
		assert.equal(div.attributes.length, 0);
	}
});
