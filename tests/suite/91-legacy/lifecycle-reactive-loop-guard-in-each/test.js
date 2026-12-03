import { defineTest } from '#harness';

export default defineTest({
	spec: ['legacy.reactive.once-per-flush', 'legacy.lifecycle.reactive-before'],
	description: 'Mutually dependent reactive statements in many instances that also have beforeUpdate callbacks run once per flush and do not loop (ported from runtime-legacy/before-render-chain-2)',
	kind: 'runtime',
	test({ target, assert, flushSync }) {
		const buttons = target.querySelectorAll('button');
		assert.equal(buttons.length, 20);
		assert.equal(buttons[0].textContent, '1 / 1');
		buttons[0].click();
		flushSync();
		assert.equal(buttons[0].textContent, '3 / 2');
		assert.equal(buttons[1].textContent, '1 / 1');
	}
});
