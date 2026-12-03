import { defineTest } from '#harness';
import { stripClient, stripServer } from '../_lib/wrapper.js';

export default defineTest({
	spec: ["css.custom-property.not-prop"],
	description: "Custom property attributes are not props",
	kind: 'runtime',

	test({ target, assert }) {
		assert.htmlEqual(stripClient(target), '<svelte-css-wrapper><p>title</p></svelte-css-wrapper>');
	},

	testServer({ html, assert }) {
		assert.htmlEqual(stripServer(html), '<svelte-css-wrapper><p>title</p></svelte-css-wrapper>');
	}
});
