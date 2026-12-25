import { defineTest } from '#harness';

export default defineTest({
	spec: ['bind.server.textarea'],
	description: 'A bound value that starts with a line feed is rendered with an extra line feed, so that the HTML parser keeps the first one (expected to fail in server mode on the reference)',
	kind: 'runtime',
	test: ({ target, assert }) => {
		assert.equal(target.querySelector('textarea').value, '\nx');
	},
	testServer: ({ html, assert }) => {
		assert.ok(html.includes('<textarea>\n\nx</textarea>'));
	}
});
