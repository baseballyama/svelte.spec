import { defineTest } from '#harness';

export default defineTest({
	spec: ['await.hydrate.mismatch'],
	description: 'When the server rendered the then clause for a non-thenable but the client value is a thenable, hydration replaces the server content with the pending fragment',
	kind: 'runtime',
	html: '<output><i>pending</i></output>',
	ssrHtml: '<output><b>server</b></output>'
});
