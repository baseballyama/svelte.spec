import { defineTest } from '#harness';

export default defineTest({
	spec: ['reactivity.effect.resume', 'reactivity.inv.no-lost-updates', 'reactivity.inv.inert-resume'],
	description: 'When a paused subtree is resumed, its effects whose dependencies changed while paused are scheduled and re-run',
	kind: 'runtime',
	modes: ['client', 'hydrate'],
	test({ target, assert, flushSync, logs, raf }) {
		const [hide, show, inc] = target.querySelectorAll('button');
		logs.length = 0;
		hide.click();
		flushSync();
		inc.click();
		flushSync();
		raf.tick(50);
		show.click();
		flushSync();
		assert.deepEqual(logs, ['render 1']);
		assert.htmlEqual(target.querySelector('p').innerHTML, '1');
	}
});
