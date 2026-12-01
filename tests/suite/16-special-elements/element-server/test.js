import { defineTest } from '#harness';

export default defineTest({
	spec: ['svelte-element.server'],
	description: 'Server output of svelte:element: start tag with attributes, content, end tag; void without content; falsy nothing',
	kind: 'ssr',
	html: '<custom-el title="a&quot;b"><span>2</span></custom-el><img alt="x">'
});
