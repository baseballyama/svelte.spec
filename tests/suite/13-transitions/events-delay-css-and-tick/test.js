import { defineTest } from '#harness';

// ported from svelte/tests/runtime-runes/samples/transition-delayed, transition-delayed-events-css and transition-delayed-events-js
export default defineTest({
	spec: ['transition.run.delay', 'transition.events.order', 'transition.run.intro-initial-state'],
	description: 'With a delay, start events are dispatched when the delay has elapsed and end events when the duration has, for css and tick transitions, in both directions',
	kind: 'runtime',
	html: '<button>toggle</button>',

	test({ target, assert, flushSync, raf, logs }) {
		const [btn] = target.querySelectorAll('button');
		const sorted = () => [...logs].sort();
		btn.click();
		flushSync();
		const [css, js] = target.querySelectorAll('p');
		assert.deepEqual(logs, []);
		assert.equal(css.style.opacity, '0');
		assert.equal(js.dataset.t, '0');
		raf.tick(1);
		assert.deepEqual(logs, []);
		raf.tick(100);
		assert.deepEqual(sorted(), ['css introstart', 'js introstart']);
		raf.tick(150);
		assert.equal(css.style.opacity, '0.5');
		assert.equal(js.dataset.t, '0.5');
		raf.tick(200);
		assert.deepEqual(sorted(), ['css introend', 'css introstart', 'js introend', 'js introstart']);

		logs.length = 0;
		btn.click();
		flushSync();
		raf.tick(201);
		assert.deepEqual(logs, []);
		raf.tick(275);
		assert.equal(css.style.opacity, '');
		raf.tick(300);
		assert.deepEqual(sorted(), ['css outrostart', 'js outrostart']);
		raf.tick(350);
		assert.equal(css.style.opacity, '0.5');
		raf.tick(400);
		assert.deepEqual(sorted(), ['css outroend', 'css outrostart', 'js outroend', 'js outrostart']);
		assert.htmlEqual(target.innerHTML, '<button>toggle</button>');
	}
});
