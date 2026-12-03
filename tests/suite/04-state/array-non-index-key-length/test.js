import { defineTest } from '#harness';

export default defineTest({
	spec: ['state.array.length', 'sec-stateproxyset'],
	description: 'Only an array index extends the length of an array state proxy; String keys that are not array indices, such as 01, " 1 ", 1e1 and the empty String, leave it unchanged, as for an ordinary array',
	kind: 'runtime',
	html: '<output>0 3</output>'
});
