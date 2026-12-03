import { defineTest } from '#harness';

export default defineTest({
	spec: ['reactivity.effect.paused-not-run', 'reactivity.inv.inert-resume'],
	description: 'Effects in a subtree that is paused (playing an outro) are inert: they do not re-run when their dependencies change',
	kind: 'runtime',
	modes: ['client', 'hydrate'],
	test({ target, assert, flushSync, logs, raf }) {
		const [hide, , inc] = target.querySelectorAll('button');
		logs.length = 0;
		hide.click();
		flushSync();
		inc.click();
		flushSync();
		assert.deepEqual(logs, []);
		assert.htmlEqual(target.querySelector('p').innerHTML, '0');
		raf.tick(200);
		assert.equal(target.querySelector('p'), null);
	}
});
