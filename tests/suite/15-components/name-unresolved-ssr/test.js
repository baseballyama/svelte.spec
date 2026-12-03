import { defineTest } from '#harness';

export default defineTest({
	spec: ['component.name.unresolved'],
	description: 'Server rendering a component element whose name resolves to no binding and no global variable throws a ReferenceError: reading the body of the render result throws it (the server counterpart of name-unresolved; render is called during the server rendering of the entry component)',
	kind: 'ssr',
	html: '<output>ReferenceError</output>'
});
