import { defineTest } from '#harness';

export default defineTest({
	spec: ['transition.intro.hydrate-option'],
	description: 'hydrate with the default intro plays no global intro, also when the component contains a svelte:element (hydrate mode only: the client mode mounts with intros enabled)',
	kind: 'runtime',
	modes: ['hydrate'],
	html: '<p class="before"></p><div></div><p class="after"></p>',

	test({ assert, flushSync, logs }) {
		flushSync();
		assert.deepEqual(logs, []);
	}
});
