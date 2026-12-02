import { defineTest } from '#harness';

export default defineTest({
	spec: ['bindable.bind-undefined'],
	description: 'Binding undefined to a renamed bindable prop with a fallback throws props_invalid_value (adapted from runtime-runes/props-bound-fallback; no server mode: server rendering does not check this)',
	kind: 'runtime',
	modes: ['client', 'hydrate'],
	runtimeError: 'props_invalid_value'
});
