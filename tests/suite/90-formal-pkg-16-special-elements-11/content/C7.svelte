<script>
	import { f, log, source } from './lib.svelte.js';
	let { up, ev } = $props();
	const d0 = $derived(f('e', {}, () => source.b));
	$effect(() => log(f('nested-in-if', {}, () => d0)));
</script>

{#if true}{f('v', {}, () => d0)}{/if}
