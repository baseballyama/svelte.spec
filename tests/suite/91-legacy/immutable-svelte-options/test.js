import { defineTest } from '#harness';

export default defineTest({
	spec: ['legacy.immutable.equality', 'legacy.immutable.svelte-options'],
	description: '<svelte:options immutable> has the effect of the immutable compile option',
	kind: 'runtime',
	modes: ['client', 'hydrate'],
	warnings: [],
	html: '<button>same</button><p>1</p>',
	test({ target, assert, flushSync }) {
		const [same] = target.querySelectorAll('button');
		same.click();
		flushSync();
		assert.htmlEqual(target.innerHTML, '<button>same</button><p>1</p>');
	}
});
