import { defineTest } from '#harness';

export default defineTest({
	spec: ['legacy.on.element', 'legacy.on.modifier.prevent-default'],
	description: 'After a keyed each block is filled and reordered, the listeners of its items (with and without modifiers) call the handler of their own item with the current value of the item, in the reversed order and after the order is restored (ported from runtime-legacy/event-handler-each-modifier)',
	kind: 'runtime',
	test({ target, assert, flushSync, logs, window }) {
		const next = target.querySelector('.next');
		const click = () => new window.MouseEvent('click', { bubbles: true, cancelable: true });
		const clickAll = () => {
			for (const div of target.querySelectorAll('div')) {
				for (const button of div.querySelectorAll('button')) button.dispatchEvent(click());
			}
		};
		const expected = (labels) => labels.flatMap((l) => [[l, 'normal', false], [l, 'modifier', true]]);

		next.click();
		flushSync();
		clickAll();
		assert.deepEqual(logs.splice(0), expected(['item1@v1', 'item2@v1', 'item3@v1']));

		next.click();
		flushSync();
		clickAll();
		assert.deepEqual(logs.splice(0), expected(['item3@v2', 'item2@v2', 'item1@v2']));

		next.click();
		flushSync();
		clickAll();
		assert.deepEqual(logs.splice(0), expected(['item1@v3', 'item2@v3', 'item3@v3']));
	}
});
