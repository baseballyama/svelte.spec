import { defineTest } from '#harness';

export default defineTest({
	spec: ['await.sync-settle'],
	description: 'A thenable that fulfils synchronously inside then renders the then clause, also during hydration (reference bug: hydration renders the pending element with the then content)',
	kind: 'runtime',
	html: '<output><b>ok</b></output>',
	ssrHtml: '<output><i>pending</i></output>'
});
