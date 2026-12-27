<svelte:options runes={true} />
<script>
	import { ask } from './record.js';
	import Deep_0 from './Deep_0.svelte';
	let { s0, s1 } = $props();
</script>
<b>{await ask(0, (s0 + 1))}</b><Deep_0 v1={s1} />{#if s1}<u>{s0}</u>{/if}end
