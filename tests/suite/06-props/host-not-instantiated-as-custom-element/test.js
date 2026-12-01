import { defineTest } from '#harness';

export default defineTest({
	spec: ['host.not-custom-element'],
	description: 'When a custom element component is instantiated as a regular component, or rendered on the server, $host() returns undefined',
	kind: 'runtime',
	compileOptions: { customElement: true },
	props: { label: 'host:' },
	html: '<p>host: undefined</p>'
});
