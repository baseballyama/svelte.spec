import { defineTest } from '#harness';

export default defineTest({
	spec: ['legacy.props.unused', 'markup.ignore.script'],
	description: 'Pair of export-let-unused-svelte-ignore: when the declaration without the svelte-ignore comment is used, no export_let_unused is emitted, so the comment applies to the declaration it precedes and not to a later one',
	kind: 'compile',
	warnings: []
});
