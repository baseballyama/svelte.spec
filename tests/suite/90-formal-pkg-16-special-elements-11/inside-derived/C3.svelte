<script>
	import { f, handler } from './lib.svelte.js';
	import C4 from './C4.svelte';
	let { up, ev } = $props();
	const d0 = $derived(f('g', { boom: ['g!'] }));
</script>

<svelte:boundary onerror={handler('reader2')}><C4 up={[() => d0]} ev={ev} /></svelte:boundary><p>p</p>
