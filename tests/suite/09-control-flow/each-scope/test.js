import { defineTest } from '#harness';

export default defineTest({
	spec: ['each.scope'],
	description: 'The collection expression and the else clause are in the enclosing scope; the context and index are in scope in the body and key only; nested blocks see outer contexts',
	kind: 'runtime',
	html: '<p>[0:a][1:b]</p><p>outer index</p><p>outer x</p><p>k</p><p>ab</p>'
});
