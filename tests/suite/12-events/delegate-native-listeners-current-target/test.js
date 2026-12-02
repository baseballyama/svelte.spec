import { defineTest } from '#harness';

export default defineTest({
	spec: ['event.delegate.current-target', 'event.delegate.after-native'],
	description: 'Native listeners on an ancestor inside the target and on the document see the currentTarget given by the DOM, before and after the delegated handler; the delegated handler of a button sees the button as currentTarget when a descendant is clicked (ported from runtime-runes/event-attribute-delegation-8 and event-prop-current-target)',
	kind: 'runtime',
	compileOptions: { runes: true },
	modes: ['client', 'hydrate'],
	test({ target, assert, logs }) {
		target.querySelector('span').click();
		assert.deepEqual(logs, [['app', true], ['button', false], ['document', true]]);
	}
});
