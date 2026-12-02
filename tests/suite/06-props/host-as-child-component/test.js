import { defineTest } from '#harness';

export default defineTest({
	spec: ['host.not-custom-element'],
	description: 'A custom element component used as a child component (not through its custom element) gets undefined from $host(), on the client, on the server and when hydrated',
	kind: 'runtime',
	compileOptions: { customElement: true },
	html: '<p>child undefined</p>'
});
