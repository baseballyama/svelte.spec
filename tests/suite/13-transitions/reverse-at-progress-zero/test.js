import { defineTest } from '#harness';

export default defineTest({
	spec: ['transition.reverse.intro-to-outro', 'transition.events.deactivated'],
	description: 'An intro reversed before any time has elapsed is at progress 0, so the outro that replaces it has no duration: the content is removed as soon as the outro starts, and no introend is dispatched',
	kind: 'runtime',
	html: '<button>toggle</button>',

	test({ target, assert, flushSync, raf, logs }) {
		const [btn] = target.querySelectorAll('button');
		raf.tick(10);
		btn.click();
		flushSync();
		btn.click();
		flushSync();
		raf.tick(10);
		raf.tick(11);
		assert.equal(target.querySelector('p'), null);
		assert.deepEqual(logs, ['outrostart', 'outroend']);
	}
});
