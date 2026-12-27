<script>
	import { f, source } from './lib.svelte.js';
	let { up, ev } = $props();
	const d0 = $derived(f('d', { boom: [0, '1', 'd!'] }, () => source.a));
</script>

<svelte:boundary>{#if true}{f('t', {}, () => d0)}{/if}</svelte:boundary>
