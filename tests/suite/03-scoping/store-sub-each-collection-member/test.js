import { defineTest } from '#harness';

export default defineTest({
	spec: ['store.sub.each-item-mutation'],
	description: 'A collection expression that is a member path rooted at a store subscription calls set after a write to an item member. Server mode is omitted because whether the server render calls set after an each item write is implementation-defined (Annex E)',
	kind: 'runtime',
	compileOptions: { runes: true },
	modes: ['client', 'hydrate'],
	html: '<input><p>item store</p>',

	test({ target, assert, flushSync, window }) {
		const input = target.querySelector('input');
		input.value = 'changed';
		input.dispatchEvent(new window.Event('input'));
		flushSync();
		assert.htmlEqual(target.innerHTML, '<input><p>changed</p>');
	}
});
