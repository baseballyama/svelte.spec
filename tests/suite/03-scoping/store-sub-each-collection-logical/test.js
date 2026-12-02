import { defineTest } from '#harness';

export default defineTest({
	spec: ['store.sub.each-item-mutation'],
	description: 'A collection expression in which the store subscription is an operand of a logical expression still calls set after a write to an item member. Server mode is omitted because whether the server render calls set after an each item write is implementation-defined (Annex E)',
	kind: 'runtime',
	compileOptions: { runes: true },
	modes: ['client', 'hydrate'],
	html: '<input><p>initial</p>',

	test({ target, assert, flushSync, window }) {
		const input = target.querySelector('input');
		input.value = 'changed';
		input.dispatchEvent(new window.Event('input'));
		flushSync();
		assert.htmlEqual(target.innerHTML, '<input><p>changed</p>');
	}
});
