import { defineTest } from '#harness';

export default defineTest({
	spec: ['markup.whitespace.collapse-between', 'markup.whitespace.server'],
	description: 'A snippet block does not render in place: the white space around it collapses as if it were absent',
	kind: 'runtime',
	test: ({ target, assert }) => {
		assert.equal(target.textContent?.replace(/\s+/g, ' ').trim(), 'A B C D');
	},
	testServer: ({ html, assert }) => {
		assert.equal(html.replace(/<!--[^>]*-->/g, '').replace(/\s+/g, ' ').trim(), 'A B C D');
	}
});
