import { defineTest } from '#harness';

export default defineTest({
spec: ['source.interface.named-exports', 'source.interface.default-export'],
	description: 'The named exports of a component module are those of its module script, with live bindings; a component without a module script only has a default export',
	kind: 'runtime',
	html: '<p>answer,count,default,fromHelper,increment</p><p>default</p><p>42 helper 1</p><p>child</p>'
});
