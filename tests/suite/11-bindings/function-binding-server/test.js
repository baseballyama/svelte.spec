import { defineTest } from '#harness';

export default defineTest({
	spec: ['bind.server.function'],
	description: 'Server rendering of a function binding uses the value returned by the getter',
	kind: 'ssr',
	html: '<input value="x!" /><details open></details>'
});
