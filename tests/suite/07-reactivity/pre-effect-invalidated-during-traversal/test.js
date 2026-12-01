import { defineTest } from '#harness';

export default defineTest({
	spec: ['reactivity.effect.invalidated-during-traversal'],
	description: 'A write made by a pre effect during the traversal re-runs dirty effects that come later in tree order in the same traversal, while an effect earlier in tree order runs in the next batch, after the user effects of the current one',
	kind: 'runtime',
	modes: ['client', 'hydrate'],
	test({ target, assert, flushSync, logs }) {
		logs.length = 0;
		target.querySelector('button').click();
		flushSync();
		assert.deepEqual(logs, ['child pre 1', 'render m 10', 'child effect 1', 'parent effect m=10 n=1', 'parent pre m=10']);
		assert.htmlEqual(target.querySelector('p').innerHTML, '10');
	}
});
