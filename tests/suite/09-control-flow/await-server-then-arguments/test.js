import { defineTest } from '#harness';

export default defineTest({
	spec: ['await.server.rejection'],
	description: 'Server rendering calls then once with null and a function',
	kind: 'ssr',
	html: '<p><i>pending</i></p><p>null,function</p>'
});
