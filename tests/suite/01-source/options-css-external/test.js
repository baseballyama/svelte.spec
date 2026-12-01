import { defineTest } from '#harness';

export default defineTest({
spec: ['options.css.external'],
	description: 'With css: "external" (the default), server rendering does not put the styles in the head',
	kind: 'ssr',
	html: '<p>styled</p>',

	testServer({ head, assert }) {
		assert.doesNotMatch(head, /<style/);
	}
});
