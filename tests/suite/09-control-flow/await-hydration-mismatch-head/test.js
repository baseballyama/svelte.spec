import { defineTest } from '#harness';

export default defineTest({
	spec: ['await.hydrate.mismatch'],
	description: 'When the server rendered the pending fragment and the client renders the then clause, the head content that a component of the pending fragment rendered is removed (expected failure in hydrate mode: the server-rendered nodes stay in document.head). Client and hydrate only: checks the document after mounting',
	kind: 'runtime',
	modes: ['client', 'hydrate'],
	html: '<b>client</b>',
	test({ assert, document }) {
		assert.equal(document.head.querySelectorAll('meta[name="spec-head"]').length, 0);
	}
});
