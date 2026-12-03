import { defineTest } from '#harness';

export default defineTest({
	spec: ['legacy.state.each-item', 'legacy.state.each-item-assign'],
	description: 'Binding a property of an each item invalidates the const collection, so a sibling each block over the same collection is updated (ported from runtime-legacy/mutation-tracking-across-sibling-scopes)',
	kind: 'runtime',
	test({ target, assert, flushSync, window }) {
		assert.htmlEqual(target.querySelector('div').innerHTML, '<span>+</span><span>-</span>');
		const input = target.querySelector('input');
		input.checked = false;
		input.dispatchEvent(new window.Event('change'));
		flushSync();
		assert.htmlEqual(target.querySelector('div').innerHTML, '<span>-</span><span>-</span>');
	}
});
