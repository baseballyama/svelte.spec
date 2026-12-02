import { defineTest } from '#harness';

export default defineTest({
	spec: ['await.value-pattern', 'await.server.value'],
	description: 'Server rendering binds a destructuring value pattern of a non-thenable value',
	kind: 'ssr',
	html: '<p>2:4:5:6:12</p><p>dflt</p>'
});
