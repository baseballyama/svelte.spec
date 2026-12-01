import { defineTest } from '#harness';

export default defineTest({
	spec: ["ce.slot.regular-instance", "ce.server.ordinary"],
	description: "A custom element component used as a child component renders its slots like an ordinary component, on the client, on the server and when hydrating",
	kind: 'runtime',
	compileOptions: { customElement: true },
	html: '<span>passed</span> <i>a fallback</i>'
});
