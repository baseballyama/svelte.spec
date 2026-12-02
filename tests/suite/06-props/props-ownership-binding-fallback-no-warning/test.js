import { defineTest } from '#harness';

export default defineTest({
	spec: ['props.ownership.binding'],
	description: 'Binding a child to a prop whose proxied fallback is in use (the prop is absent from the props object) does not warn (ported from runtime-runes/ownership-invalid-binding-bindable-fallback)',
	kind: 'runtime',
	compileOptions: { dev: true },
	runtimeWarnings: [],
	html: '<p>{}</p>'
});
