import { defineTest } from '#harness';

export default defineTest({
	spec: ['legacy.let.runes-mode'],
	description: 'let: directives work in runes mode without a warning',
	kind: 'runtime',
	warnings: [],
	html: 'ok'
});
