<script>
	import { f } from './lib.svelte.js';
	let { up, ev } = $props();
	const d0 = $derived(f('derived', { boom: ['derived!'] }));
</script>

{#if true}{@html f('d', {}, () => d0)}{/if}
