import { defineTest } from '#harness';

export default defineTest({
	spec: ['store.sub.each-item-mutation', 'store.sub.bind'],
	description: 'In legacy mode, bind: to a destructured each context whose collection reads a store subscription writes the element and calls set. Server mode is omitted because whether the server render calls set after an each item write is implementation-defined (Annex E)',
	kind: 'runtime',
	compileOptions: { runes: false },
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
