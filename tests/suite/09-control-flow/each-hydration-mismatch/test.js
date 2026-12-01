import { defineTest } from '#harness';

export default defineTest({
	spec: ['each.hydrate.mismatch'],
	description: 'When the server rendered the else clause but the client list is not empty, hydration replaces the server content of the block',
	kind: 'runtime',
	html: '<output><i>a</i><i>b</i></output>',
	ssrHtml: '<output><b>empty</b></output>'
});
