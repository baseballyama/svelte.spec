import { defineTest } from '#harness';

export default defineTest({
	spec: ['scope.shadowing', 'scope.each'],
	description: 'In legacy mode, an each item named like its collection shadows it in the body; binding to it, or to a member keyed by it, writes through',
	kind: 'runtime',
	compileOptions: { runes: false },
	html: 'Hello <input><input><p>K</p>',
	ssrHtml: 'Hello <input value="Hello"><input value="K"><p>K</p>',

	test({ target, assert, flushSync, window }) {
		const [i1, i2] = target.querySelectorAll('input');
		i1.value = 'abcd';
		i1.dispatchEvent(new window.Event('input'));
		flushSync();
		i2.value = 'L';
		i2.dispatchEvent(new window.Event('input'));
		flushSync();
		assert.htmlEqual(target.innerHTML, 'abcd <input><input><p>L</p>');
	}
});
