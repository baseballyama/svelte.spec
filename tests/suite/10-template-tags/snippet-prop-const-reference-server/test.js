import { defineTest } from '#harness';

export default defineTest({
	spec: ['snippet.props.const-reference'],
	description: 'Without experimental.async, a snippet prop that references a const tag of the implicit children content compiles, and rendering it on the server throws a ReferenceError (no other binding of that name is in scope and the value is not known at compile time)',
	kind: 'ssr',
	html: '<p>ReferenceError</p>'
});
