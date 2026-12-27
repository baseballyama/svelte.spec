<script>
	import { f, source } from './lib.svelte.js';
	let { up, ev } = $props();
</script>

{#if true}{f('f26', {}, () => source.b)}{/if}
