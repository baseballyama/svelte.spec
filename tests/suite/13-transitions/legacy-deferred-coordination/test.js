import { defineTest } from '#harness';

// ported from svelte/tests/runtime-legacy/samples/transition-js-deferred and transition-js-deferred-b
export default defineTest({
	spec: ['transition.fn.deferred'],
	description: 'Deferred configurations are called after every transition function of the flush has been called, so the intro and the outro requested by one update can coordinate',
	kind: 'runtime',
	html: '<button>toggle</button><div class="b">b</div>',

	test({ target, assert, flushSync, raf, logs }) {
		raf.tick(100);
		logs.length = 0;
		const [btn] = target.querySelectorAll('button');
		btn.click();
		flushSync();
		assert.deepEqual([...logs].sort(), ['bar sees a', 'foo sees b']);
		const a = /** @type {HTMLElement} */ (target.querySelector('.a'));
		raf.tick(150);
		assert.equal(a.dataset.t, '0.5');
		raf.tick(200);
		assert.htmlEqual(target.innerHTML, '<button>toggle</button><div class="a" data-t="1">a</div>');
	}
});
