import { defineTest } from '#harness';

export default defineTest({
	spec: ['each.hydrate.mismatch'],
	description: 'When the client list is empty and the server rendered items, the head content that components of the items rendered is removed (expected failure in hydrate mode: the server-rendered nodes stay in document.head). Client and hydrate only: checks the document after mounting',
	kind: 'runtime',
	modes: ['client', 'hydrate'],
	html: '<b>client</b>',
	test({ assert, document }) {
		assert.equal(document.head.querySelectorAll('meta[name="spec-head"]').length, 0);
	}
});
