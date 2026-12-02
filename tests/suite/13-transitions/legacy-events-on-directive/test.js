import { defineTest } from '#harness';

// ported from svelte/tests/runtime-legacy/samples/transition-js-events and transition-js-events-in-out
export default defineTest({
	spec: ['transition.events.handlers', 'transition.events', 'transition.intro.local'],
	description: 'In legacy mode, transition events can be handled with on: directives, and a handler may update state',
	kind: 'runtime',
	html: '<button>toggle</button><p>waiting</p>',

	test({ target, assert, flushSync, raf, logs }) {
		const [btn] = target.querySelectorAll('button');
		btn.click();
		flushSync();
		raf.tick(0);
		assert.deepEqual([...logs].sort(), ['introstart a', 'introstart b']);
		assert.htmlEqual(target.innerHTML, '<button>toggle</button><p>introstart</p><span>a</span><span>b</span>');
		raf.tick(100);
		flushSync();
		assert.htmlEqual(target.innerHTML, '<button>toggle</button><p>introend</p><span>a</span><span>b</span>');
		logs.length = 0;
		btn.click();
		flushSync();
		raf.tick(100);
		assert.deepEqual([...logs].sort(), ['outrostart a', 'outrostart b']);
		raf.tick(200);
		flushSync();
		assert.deepEqual([...logs].sort(), ['outroend a', 'outroend b', 'outrostart a', 'outrostart b']);
		assert.htmlEqual(target.innerHTML, '<button>toggle</button><p>outroend</p>');
	}
});
