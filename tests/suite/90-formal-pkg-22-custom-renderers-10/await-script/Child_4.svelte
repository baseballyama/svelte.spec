<svelte:options runes={true} customRenderer="./z.js" />
<script>
	import { ask } from './record.js';
	import Deep_4 from './Deep_4.svelte';
	let { s0, s1 } = $props();
	const a0 = $derived(await ask(0, (s0 + 1)));
</script>
<b>{a0}</b><Deep_4 v1={s1} />{#if s1}<u>{s0}</u>{/if}end
