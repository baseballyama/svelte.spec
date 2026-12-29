import { defineTest } from '#harness';

export default defineTest({
	spec: ['conformance.profile.hydration', 'await.hydrate.pending', 'svelte-boundary.hydrate.pending'],
	description:
		'Hydration starts from the server-rendered pending contents: the effects of the pending snippet of a boundary run although mount never creates it; after that the component behaves as a mounted one',
	kind: 'runtime',
	html: '<button>0</button><i>await</i><p>content 0</p>',
	ssrHtml: '<button>0</button><i>await</i><i>boundary</i>',
	test({ target, assert, flushSync, logs, mode }) {
		assert.deepEqual(
			[...logs].sort(),
			mode === 'hydrate' ? ['await effect', 'boundary effect', 'boundary teardown'] : ['await effect']
		);
		target.querySelector('button').click();
		flushSync();
		assert.htmlEqual(target.innerHTML, '<button>1</button><i>await</i><p>content 1</p>');
	}
});
