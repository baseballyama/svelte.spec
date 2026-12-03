import { defineTest } from '#harness';

export default defineTest({
	spec: ['scope.top-level-snippet-dollar', 'scope.resolution'],
	description: 'In the template, a reference named like a root snippet $count resolves to the snippet, not to a subscription to the store count',
	kind: 'runtime',
	compileOptions: { runes: true },
	html: '<b>snippet</b><p><b>snippet</b> function</p>'
});
