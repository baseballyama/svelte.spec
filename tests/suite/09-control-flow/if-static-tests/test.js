import { defineTest } from '#harness';

export default defineTest({
	spec: ['if.select', 'if.server'],
	description: 'If blocks whose tests are constant expressions select their branch on the client, on the server and when hydrating',
	kind: 'runtime',
	html: '<p>a</p><p>b</p><p>c</p><p></p><p><span>yes</span></p>'
});
