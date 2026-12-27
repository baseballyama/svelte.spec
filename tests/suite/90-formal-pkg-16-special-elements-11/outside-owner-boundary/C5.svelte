<script>
	import { f, source } from './lib.svelte.js';
	import C6 from './C6.svelte';
	let { up, ev } = $props();
	const d0 = $derived(f('d', { boom: [0, '1', 'd!'] }, () => source.a));
</script>

<C6 up={[() => d0]} ev={ev} />
