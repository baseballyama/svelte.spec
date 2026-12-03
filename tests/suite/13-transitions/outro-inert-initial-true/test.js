import { defineTest } from '#harness';
import { uninstallInert } from './inert.js';

// ported from svelte/tests/runtime-legacy/samples/transition-inert (extended with an initially inert element)
export default defineTest({
	spec: ['transition.outro.inert'],
	description: 'Elements are inert while their outros run; when selected again, an element that was inert when created stays inert and the others are not; elements created again after the outro are not made inert',
	kind: 'runtime',
	ssrHtml: '<button>toggle</button><button class="a">a</button><button class="b">b</button><button inert="" class="c">c</button>',

	testServer() {
		uninstallInert();
	},

	test({ target, assert, flushSync, raf }) {
		try {
			const [toggle] = target.querySelectorAll('button');
			const el = (/** @type {string} */ c) => /** @type {HTMLElement} */ (target.querySelector('.' + c));
			const click = () => {
				toggle.click();
				flushSync();
			};
			click();
			raf.tick(50);
			assert.deepEqual([!!el('a').inert, !!el('b').inert, !!el('c').inert], [true, true, true]);
			click();
			assert.deepEqual([!!el('a').inert, !!el('b').inert, !!el('c').inert], [false, false, true]);
			click();
			raf.tick(200);
			assert.equal(target.querySelector('.a'), null);
			click();
			raf.tick(300);
			assert.deepEqual([!!el('a').inert, !!el('b').inert, !!el('c').inert], [false, false, true]);
		} finally {
			uninstallInert();
		}
	}
});
