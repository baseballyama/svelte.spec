import { defineTest } from '#harness';

export default defineTest({
	spec: ['svelte-element.hydrate'],
	description: 'When the content of a svelte:element differs between the server and the client, hydration keeps the server-rendered element and the nodes after it, and the content is the client content',
	kind: 'runtime',
	ssrHtml: '<div><span>server</span></div><p id="after">after</p>',
	html: '<div><p>client</p></div><p id="after">after</p>'
});
