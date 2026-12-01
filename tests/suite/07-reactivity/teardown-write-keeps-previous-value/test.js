import { defineTest } from '#harness';

export default defineTest({
	spec: ['reactivity.effect.teardown-own-writes', 'reactivity.effect.teardown-previous-values'],
	description: 'A write made by a teardown during a flush is visible to the teardown: the teardown sees the value from before the batch (3), writes it back, and the effect then runs once more with that value and the flush settles (client and hydrate: effects do not run on the server)',
	kind: 'runtime',
	modes: ['client', 'hydrate'],
	html: '<button>set</button><p>3</p>',
	test({ assert, target, logs, flushSync }) {
		assert.deepEqual(logs, ['run 3']);
		target.querySelector('button').click();
		flushSync();
		assert.deepEqual(logs, ['run 3', 'run 3']);
		assert.htmlEqual(target.innerHTML, '<button>set</button><p>3</p>');
	}
});
