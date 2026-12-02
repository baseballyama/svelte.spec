import { defineTest } from '#harness';

export default defineTest({
	spec: ["css.custom-property.server"],
	description: "Quotes in a custom property value are escaped in the server output and cannot create attributes (ported from the reference test runtime-legacy/css-vars-escape)",
	kind: 'runtime',
	modes: ['server', 'hydrate'],
	props: { attack: '" onload="alert(1)" data-nothing="not important' },
	ssrHtml: '<svelte-css-wrapper style="display: contents; --color: &quot; onload=&quot;alert(1)&quot; data-nothing=&quot;not important;"><div>hi</div></svelte-css-wrapper>',

	test({ target, assert, window, document, flushSync, tick, mode }) {
		const wrapper = /** @type {Element} */ (target.querySelector('svelte-css-wrapper'));
		assert.equal(wrapper.hasAttribute('onload'), false);
		assert.equal(wrapper.hasAttribute('data-nothing'), false);
	}
});
