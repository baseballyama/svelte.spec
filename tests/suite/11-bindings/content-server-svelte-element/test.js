import { defineTest } from '#harness';

export default defineTest({
	spec: ['bind.server.content'],
	description: 'The server renders the value of a content binding on svelte:element as the content of the element (client and server only: the test is about the server output; expected to fail in server mode on the reference, which renders the children)',
	kind: 'runtime',
	modes: ['client', 'server'],
	html: '<section contenteditable="true">a &amp; b</section> <section contenteditable="true"><b>bold</b></section>'
});
