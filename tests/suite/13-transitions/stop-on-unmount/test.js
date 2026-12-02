import { defineTest } from '#harness';

// adapted from svelte/tests/runtime-legacy/samples/transition-js-destroyed-before-end
export default defineTest({
	spec: ['transition.stop'],
	description: 'Unmounting a component while one of its outros runs aborts the outro: its element is removed and no further tick calls or events occur',
	kind: 'runtime',
	html: '<section></section><button>mount</button><button>unmount</button>',

	test({ target, assert, flushSync, raf, logs }) {
		const [mountButton, unmountButton] = target.querySelectorAll('section ~ button');
		mountButton.click();
		flushSync();
		/** @type {HTMLElement} */ (target.querySelector('section button')).click();
		flushSync();
		raf.tick(50);
		assert.equal(logs.at(-1), 'tick 0.5');
		unmountButton.click();
		flushSync();
		assert.htmlEqual(/** @type {HTMLElement} */ (target.querySelector('section')).innerHTML, '');
		logs.length = 0;
		raf.tick(100);
		raf.tick(150);
		assert.deepEqual(logs, []);
	}
});
