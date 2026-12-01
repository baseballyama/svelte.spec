import { defineTest } from '#harness';

export default defineTest({
	spec: ['bind.syntax.quoted'],
	description: 'A quoted value consisting of exactly one expression tag is accepted',
	kind: 'compile',
	warnings: []
});
