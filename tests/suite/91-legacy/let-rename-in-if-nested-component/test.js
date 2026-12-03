import { defineTest } from '#harness';

export default defineTest({
	spec: ['legacy.let.rename', 'legacy.slot.props-reactive'],
	description: 'A renamed let: binding drives an if block in the slot content and the slot content of a nested component; both follow changes of the slot prop (ported from runtime-legacy/component-slot-nested-if)',
	kind: 'runtime',
	ssrHtml: '<input value="">',
	test({ target, assert, flushSync, window }) {
		// The bound input is kept out of the compared HTML: when the server-rendered value attribute is removed after hydration is implementation-defined (bind.hydrate.remove-defaults).
		const text = () => target.textContent.replace(/\s+/g, ' ').trim();
		const input = target.querySelector('input');
		assert.equal(input.value, '');
		assert.equal(text(), '');
		input.value = 'a';
		input.dispatchEvent(new window.Event('input'));
		flushSync();
		assert.equal(text(), 'Display: a');
		input.value = 'abc';
		input.dispatchEvent(new window.Event('input'));
		flushSync();
		assert.equal(text(), 'Display: abc');
		input.value = '';
		input.dispatchEvent(new window.Event('input'));
		flushSync();
		assert.equal(text(), '');
		assert.equal(target.querySelectorAll('input').length, 1);
	}
});
