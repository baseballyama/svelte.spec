import { defineTest } from '#harness';

export default defineTest({
	spec: ['batch.depth-limit', 'reactivity.inv.termination'],
	description: 'A flush in which effects re-run 900 times in a row completes without effect_update_depth_exceeded',
	kind: 'runtime',
	modes: ['client', 'hydrate'],
	test({ target, assert, flushSync }) {
		target.querySelector('button').click();
		flushSync();
		assert.htmlEqual(target.querySelector('p').innerHTML, '900');
	}
});
