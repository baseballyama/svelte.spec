import { defineTest } from '#harness';

export default defineTest({
	spec: ['await.hydrate.mismatch'],
	description: 'When the server rendered the pending fragment for a thenable but the client value is not a thenable, hydration replaces the server content with the then clause',
	kind: 'runtime',
	html: '<output><b>client</b></output>',
	ssrHtml: '<output><i>pending</i></output>'
});
