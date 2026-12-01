import { defineTest } from '#harness';

export default defineTest({
	spec: ['await.non-thenable', 'await.server.value'],
	description: 'A value that is not a thenable selects the then branch immediately with the value as the then value, on the client and the server; without a then clause nothing is rendered',
	kind: 'runtime',
	html: '<p>then 42</p><p>then 1</p><p>then null</p><p></p><p></p>'
});
