import { defineTest } from '#harness';

export default defineTest({
	spec: ['ce.server.ordinary', 'ce.slot.regular-instance'],
	description: 'In legacy mode, a custom element component used as a child component is server-rendered (and hydrated) as an ordinary component: slot content and fallbacks in place, no host element and no native slot',
	kind: 'runtime',
	compileOptions: { customElement: true, runes: false },
	html: '<h1>Hello you!</h1><i>fallback</i><b>default</b>'
});
