import { defineTest } from '#harness';

export default defineTest({
	spec: ['props.rest.contents'],
	description: 'The rest object reports enumerable, configurable data descriptors for its keys and none for excluded or absent keys; object spread copies exactly its keys in the order of the props object',
	kind: 'runtime',
	html: '<p>2 true true true true</p><p>{"c":3,"b":2} c,b true false</p>'
});
