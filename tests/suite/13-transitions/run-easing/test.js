import { defineTest } from '#harness';

export default defineTest({
	spec: ['transition.run.easing', 'transition.run.u', 'transition.run.css'],
	description: 'The progress passed to tick and css is the eased fraction of elapsed time, and u is 1 - t',
	kind: 'runtime',
	html: '<button>toggle</button>',

	test({ target, assert, flushSync, raf, logs }) {
		const [toggle] = target.querySelectorAll('button');
		toggle.click();
		flushSync();
		raf.tick(50);
		assert.ok(logs.includes('0.25 0.75'), JSON.stringify(logs));
		const css = logs.filter((l) => typeof l === 'string' && l.startsWith('css '));
		assert.ok(css.length >= 2);
		assert.ok(css.every((l) => l === 'css 0 1' || l === 'css 1 0'), JSON.stringify(css));
		assert.ok(css.includes('css 0 1') && css.includes('css 1 0'));

		// let the tick loop end, so that it does not outlive the test
		raf.tick(100);
		raf.tick(101);
	}
});
