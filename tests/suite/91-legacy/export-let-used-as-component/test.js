import { defineTest } from '#harness';

export default defineTest({
	spec: ['legacy.props.unused'],
	description: 'A prop referenced only as the this of svelte:component is not warned about (ported from validator/export-let-unused-svelte-component)',
	kind: 'compile',
	warnings: []
});
