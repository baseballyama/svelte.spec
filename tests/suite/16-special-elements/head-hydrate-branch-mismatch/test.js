import { defineTest } from '#harness';

export default defineTest({
	spec: ['svelte-head.hydrate', 'if.hydrate.mismatch'],
	description: 'When hydration selects a different branch than the server rendered and both branches have the same component with head content, document.head has this content once (expected failure in hydrate mode: the server-rendered nodes stay in document.head). Client and hydrate only: checks the document after mounting',
	kind: 'runtime',
	modes: ['client', 'hydrate'],
	html: '<b>client</b>',
	test({ assert, document }) {
		assert.equal(document.head.querySelectorAll('meta[name="spec-head"]').length, 1);
	}
});
