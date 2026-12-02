import { defineTest } from '#harness';

export default defineTest({
	spec: ['legacy.immutable.svelte-options', 'legacy.immutable.equality'],
	description: 'svelte:options immutable={false} takes precedence over the immutable compile option: assigning the same object invalidates the variable (ported from runtime-legacy/immutable-svelte-meta-false)',
	kind: 'runtime',
	modes: ['client', 'hydrate'],
	compileOptions: { immutable: true },
	warnings: ['options_deprecated_immutable'],
	html: '<button>same</button><p>1</p>',
	test({ target, assert, flushSync, logs }) {
		target.querySelector('button').click();
		flushSync();
		assert.deepEqual(logs, [['obj', 1], ['obj', 2]]);
		assert.htmlEqual(target.innerHTML, '<button>same</button><p>2</p>');
	}
});
