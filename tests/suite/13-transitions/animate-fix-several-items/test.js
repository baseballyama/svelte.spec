import { defineTest } from '#harness';

export default defineTest({
	spec: ['animate.fix'],
	description: 'When several items are removed by one update, the inline size of each is the size it had before any of them was taken out of the layout',
	kind: 'runtime',
	modes: ['client', 'hydrate'],

	test({ assert, target, flushSync, raf }) {
		// a fake flex container of width 300, shared equally by the items that are not absolutely positioned
		const original_gcs = globalThis.getComputedStyle;
		globalThis.getComputedStyle = (/** @type {Element} */ el) => {
			const style = original_gcs(el);
			const siblings = /** @type {HTMLElement[]} */ ([...(el.parentNode?.children ?? [])]);
			const in_flow = siblings.filter((s) => s.style.position !== 'absolute');
			return /** @type {any} */ ({ position: style.position, width: `${300 / in_flow.length}px`, height: '10px' });
		};

		try {
			const i2 = /** @type {HTMLElement} */ (target.querySelector('#i2'));
			const i3 = /** @type {HTMLElement} */ (target.querySelector('#i3'));
			target.querySelector('button').click();
			flushSync();
			assert.equal(i2.style.position, 'absolute');
			assert.equal(i3.style.position, 'absolute');
			assert.deepEqual([i2.style.width, i3.style.width], ['100px', '100px']);
			raf.tick(300);
		} finally {
			globalThis.getComputedStyle = original_gcs;
		}
	}
});
