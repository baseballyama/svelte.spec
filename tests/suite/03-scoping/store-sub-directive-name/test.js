import { defineTest } from '#harness';

export default defineTest({
	spec: ['scope.resolution', 'store.sub.declared-store'],
	description: 'The first segment of a use: directive name is a reference, so use:$store.action reads the action from a store subscription',
	kind: 'runtime',
	html: '<div>mounted</div>',
	ssrHtml: '<div>hello</div>'
});
