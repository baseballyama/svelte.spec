import { defineTest } from '#harness';

export default defineTest({
	spec: ['legacy.slot.props', 'legacy.slot.props-reactive', 'legacy.fragment.slot'],
	description: 'A slot prop may be a function that closes over the slot props of an enclosing slot; calling it after the props changed sees the current values (ported from runtime-legacy/component-slot-let-inline-function)',
	kind: 'runtime',
	html: '<button>click me</button><button class="set">set</button>',
	test({ target, assert, flushSync, logs }) {
		const [button, set] = target.querySelectorAll('button');
		button.click();
		set.click();
		flushSync();
		button.click();
		assert.deepEqual(logs, ['a: a, b: b', 'a: 1, b: 2']);
	}
});
