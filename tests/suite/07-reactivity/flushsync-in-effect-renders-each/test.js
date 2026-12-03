import { defineTest } from '#harness';

export default defineTest({
	spec: ['batch.flushsync.nested', 'reactivity.get.tracks'],
	description: 'flushSync() called by a user effect renders the {#each} items that the effect wrote, and reading the collection for that commit does not make the effect depend on it (ported from the svelte sample effect-flush-sync-each)',
	kind: 'runtime',
	modes: ['client', 'hydrate'],
	test({ target, assert, flushSync, logs }) {
		const [go, replace, runs] = target.querySelectorAll('button');
		flushSync(() => go.click());
		assert.htmlEqual(target.innerHTML, '<button>go</button><button>replace</button><button>runs</button><p>1</p><p>2</p>');
		runs.click();
		replace.click();
		flushSync();
		runs.click();
		assert.deepEqual(logs, ['runs 2', 'runs 2']);
		assert.htmlEqual(target.innerHTML, '<button>go</button><button>replace</button><button>runs</button><p>3</p>');
	}
});
