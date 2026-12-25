import { defineTest } from '#harness';

export default defineTest({
	spec: ['bind.server.select'],
	description: 'An option that svelte:element renders is selected by the bound value of the select, on the client and on the server (expected to fail in server mode on the reference, which compares only the options written as option elements)',
	kind: 'runtime',
	test: ({ target, assert }) => {
		assert.equal(target.querySelector('select').selectedIndex, 1);
	},
	testServer: ({ html, assert }) => {
		assert.match(html, /<option[^>]* selected(=""|)[^>]*>B/);
		assert.doesNotMatch(html, /<option[^>]* selected[^>]*>a/);
	}
});
