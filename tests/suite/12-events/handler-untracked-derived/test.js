import { defineTest } from '#harness';

export default defineTest({
	spec: ['event.handler.untracked'],
	description: 'A handler called synchronously from inside a $derived may read and write state without state_unsafe_mutation, and the derived does not depend on what the handler reads',
	kind: 'runtime',
	compileOptions: { runes: true },
	modes: ['client', 'hydrate'],
	test({ target, assert, logs, flushSync }) {
		flushSync();
		assert.deepEqual(logs, ['derived', 'derived', ['handler', 1]]);
		target.querySelector('button').click();
		flushSync();
		assert.deepEqual(logs, ['derived', 'derived', ['handler', 1], ['handler', 2]]);
		assert.htmlEqual(target.innerHTML, '<button>x</button><p>derived</p>');
	}
});
