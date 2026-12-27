<script>
	import { f, source } from './lib.svelte.js';
	let { up, ev } = $props();
	const d0 = $derived(f('derived', { boom: [0, '1', 'derived!'] }, () => source.a));
</script>

{#if true}{@html f('d', {}, () => d0)}{/if}
