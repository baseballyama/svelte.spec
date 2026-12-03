import { defineTest } from '#harness';
import { stripClient, stripServer } from '../_lib/wrapper.js';

export default defineTest({
	spec: ["css.custom-property.not-prop"],
	description: "In legacy mode, custom property attributes are in neither $$props nor $$restProps, also next to a spread",
	kind: 'runtime',

	test({ target, assert }) {
		assert.htmlEqual(stripClient(target), '<svelte-css-wrapper><p>t|title,id|id</p></svelte-css-wrapper>');
	},

	testServer({ html, assert }) {
		assert.htmlEqual(stripServer(html), '<svelte-css-wrapper><p>t|title,id|id</p></svelte-css-wrapper>');
	}
});
