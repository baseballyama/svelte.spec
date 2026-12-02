import { defineTest } from '#harness';

export default defineTest({
	spec: ['async.ssr.effect-pending'],
	description: 'During server rendering $effect.pending() is 0 when read in a derived and inside a boundary whose content awaits',
	kind: 'ssr',
	compileOptions: { experimental: { async: true } },
	html: '<p>0</p><p>x 0</p>'
});
