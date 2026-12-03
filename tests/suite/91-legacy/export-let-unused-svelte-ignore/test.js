import { defineTest } from '#harness';

export default defineTest({
	spec: ['legacy.props.unused', 'markup.ignore.script'],
	description: 'A svelte-ignore comment for export_let_unused suppresses the warning for the declaration it precedes only (ported from validator/svelte-ignore-export-let-unused)',
	kind: 'compile-warning',
	warnings: ['export_let_unused']
});
