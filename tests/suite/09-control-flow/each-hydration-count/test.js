import { defineTest } from '#harness';

export default defineTest({
	spec: ['each.hydrate.count'],
	description: 'When the server rendered a different non-zero number of items than the client list has, hydration ends with the client items in order, for keyed and unkeyed blocks',
	kind: 'runtime',
	html: '<p><i>a</i><i>b</i><i>c</i></p><p><i>a</i><i>b</i><i>c</i></p><p><i>a</i></p><p><i>a</i><b>a</b></p>',
	ssrHtml: '<p><i>a</i></p><p><i>a</i></p><p><i>a</i><i>b</i><i>c</i></p><p><i>a</i><b>a</b><i>b</i><b>b</b><i>c</i><b>c</b></p>'
});
