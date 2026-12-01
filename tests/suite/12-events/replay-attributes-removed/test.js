import { defineTest } from '#harness';

export default defineTest({
	spec: ["event.replay.attributes-removed"],
	description: "After hydration, a load/error element has only the attributes that client rendering gives it",
	kind: 'runtime',
	compileOptions: { runes: true },
	modes: ['client', 'hydrate'],
	html: '<img alt="a"><img alt="b" title="b"><img alt="c">'
});
