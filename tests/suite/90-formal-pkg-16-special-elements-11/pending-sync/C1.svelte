<script>
	import { f, log, source } from './lib.svelte.js';
	let { up, ev } = $props();
	log(f('no', {}, () => source.a));
</script>

{#if true}{f('no', { boom: ['no!'] })}{/if}
