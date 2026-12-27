<svelte:options runes={true} customRenderer="./z.js" />
<script>
	import { ask } from './record.js';
	import Deep_4 from './Deep_4.svelte';
	let { s0, s1 } = $props();
	const a1 = $derived(await ask(1, s0));
</script>
<i>{a1}</i><Deep_4 v1={s1} />end
