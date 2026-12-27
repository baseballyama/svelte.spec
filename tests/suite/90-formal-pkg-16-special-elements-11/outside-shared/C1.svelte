<script>
	import { f, handler, source, str } from './lib.svelte.js';
	import C2 from './C2.svelte';
	let { up, ev } = $props();
	const d0 = $derived(f('d', { boom: [0, '1', 'd!'] }, () => source.a));
</script>

<svelte:boundary onerror={handler('first')}>{#if true}{f('t', {}, () => source.a, () => d0)}{/if}</svelte:boundary><svelte:boundary onerror={handler('second')}>{#if true}{f('u', {}, () => d0)}{/if}</svelte:boundary><svelte:boundary>{#snippet failed(error)}<i>third {str(error)}</i>{/snippet}<C2 up={[() => d0]} ev={ev} /></svelte:boundary>
