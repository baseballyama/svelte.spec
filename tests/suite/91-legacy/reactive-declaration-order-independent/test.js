import { defineTest } from '#harness';

export default defineTest({
	spec: ['legacy.reactive.topological', 'legacy.reactive.initial-run'],
	description: 'Reactive statements run in dependency order regardless of source order (ported from runtime-legacy/reactive-values-non-cyclical-declaration-order-independent)',
	kind: 'runtime',
	html: '<p>2+2=4</p>'
});
