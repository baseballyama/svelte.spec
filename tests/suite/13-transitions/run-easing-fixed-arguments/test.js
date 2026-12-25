import { defineTest } from '#harness';

export default defineTest({
	spec: ['transition.run.easing', 'transition.run.intro-initial-state', 'transition.run.tick'],
	description: 'The progress at the beginning of the delay is 0 and at the end is 1, whatever the easing function returns for 0 and 1; between them the easing function applies',
	kind: 'runtime',
	modes: ['client', 'hydrate'],

	test({ target, assert, flushSync, raf, logs }) {
		target.querySelector('button')?.click();
		flushSync();
		assert.deepEqual([...logs].sort(), ['css 0 1', 'tick 0 1']);

		logs.length = 0;
		raf.tick(50);
		const css = logs.filter((s) => s.startsWith('css'));
		assert.equal(css[0], 'css 0.25 0.75');
		assert.equal(css.at(-1), 'css 0.75 0.25');

		logs.length = 0;
		raf.tick(100);
		assert.equal(logs.at(-1), 'tick 0.5 0.5');
		raf.tick(150);
		assert.equal(logs.at(-1), 'tick 1 0');
	}
});
