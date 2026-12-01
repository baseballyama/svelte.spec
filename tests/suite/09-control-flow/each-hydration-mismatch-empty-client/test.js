import { defineTest } from '#harness';

export default defineTest({
	spec: ['each.hydrate.mismatch'],
	description: 'When the server rendered items but the client list is empty, hydration replaces the server content with the else fragment, or with nothing',
	kind: 'runtime',
	html: '<p><b>empty</b></p><p></p>',
	ssrHtml: '<p><i>x</i></p><p><i>x</i></p>'
});
