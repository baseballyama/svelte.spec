import { defineTest } from '#harness';

export default defineTest({
	spec: ['event.attach.delegated', 'event.attach.direct', 'event.handler.function'],
	description: 'Handlers of elements in a keyed each block refer to their own item after items are reordered, removed and added; the index read by a handler is the current index',
	kind: 'runtime',
	compileOptions: { runes: true },
	test({ target, assert, logs, flushSync, window }) {
		const fire = () => {
			for (const b of target.querySelectorAll('.item')) {
				b.click();
				b.dispatchEvent(new window.Event('ping'));
			}
		};
		target.querySelector('.shuffle').click();
		flushSync();
		target.querySelector('.add').click();
		flushSync();
		fire();
		assert.deepEqual(logs, [['click', 'c', 0], ['ping', 'c'], ['click', 'a', 1], ['ping', 'a'], ['click', 'd', 2], ['ping', 'd']]);
	}
});
