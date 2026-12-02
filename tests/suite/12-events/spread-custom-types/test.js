import { defineTest } from '#harness';

export default defineTest({
	spec: ['event.spread.handler', 'event.spread.delegated'],
	description: 'Event attributes written after a spread attribute, of custom and of delegated types, are handlers of the element and the spread attributes are applied (ported from runtime-runes/event-attribute-after-spread and event-attribute-after-spread-2)',
	kind: 'runtime',
	compileOptions: { runes: true },
	html: '<div class="hello"></div><input class="hello">',
	test({ target, assert, flushSync, window }) {
		const div = target.querySelector('div');
		div.dispatchEvent(new window.Event('b'));
		flushSync();
		assert.htmlEqual(div.innerHTML, 'b');
		div.dispatchEvent(new window.Event('a'));
		flushSync();
		assert.htmlEqual(div.innerHTML, 'a');
		target.querySelector('input').dispatchEvent(new window.Event('input', { bubbles: true }));
		flushSync();
		assert.htmlEqual(div.innerHTML, 'input');
	}
});
