import { defineTest } from '#harness';

export default defineTest({
	spec: ['event.spread.server'],
	description: 'Server rendering omits spread properties whose lowercased key starts with on, whatever their value',
	kind: 'ssr',
	compileOptions: { runes: true },
	html: '<button title="t">x</button>'
});
