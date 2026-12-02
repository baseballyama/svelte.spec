import { defineTest } from '#harness';

export default defineTest({
	spec: ['each.hydrate.count'],
	description: 'When the server rendered other items than the client list of a keyed each block, hydration ends with the client items in list order',
	kind: 'runtime',
	html: '<p><i>b</i><i>c</i><i>a</i></p>',
	ssrHtml: '<p><i>a</i><i>b</i></p>'
});
