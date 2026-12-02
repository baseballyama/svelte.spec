import { defineTest } from '#harness';

export default defineTest({
	spec: ['event.handler.reevaluated'],
	description: 'Inside an each block, handler expressions that read the item or index the current state are read at each dispatch, after a property of an item is reassigned, after an item is replaced, and after an array element changes',
	kind: 'runtime',
	compileOptions: { runes: true },
	test({ target, assert, logs, flushSync, window }) {
		const fire = () => {
			for (const b of target.querySelectorAll('.item')) b.click();
			for (const p of target.querySelectorAll('p')) p.dispatchEvent(new window.Event('ping'));
		};
		fire();
		target.querySelector('.change').click();
		flushSync();
		fire();
		assert.deepEqual(logs, ['a1', 'b1', 'h0', 'h1', 'a2', 'b2', 'h0', 'h1 new']);
	}
});
