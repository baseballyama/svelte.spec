import { defineTest } from '#harness';

export default defineTest({
	spec: ['attr.server.serialize', 'attr.server.spread', 'html.textarea.server'],
	description: "Server rendering escapes a static attribute value once on an element with a spread attribute, and a static value of a textarea once (server only: about server rendering)",
	kind: 'runtime',
	modes: ['server'],
	html: '<span id="i" title="a&amp;b"></span><textarea>a&amp;b</textarea>',
});
