import { defineTest } from '#harness';

export default defineTest({
	spec: ['async.ssr.effect-pending'],
	description: 'During server rendering $effect.pending() is 0',
	kind: 'ssr',
	compileOptions: { experimental: { async: true } },
	html: '<p>0</p><p>1</p>'
});
