<svelte:options runes={true} customRenderer="./a.js" />
<script>
	import { ask } from './record.js';
	import Deep_1 from './Deep_1.svelte';
	let { s0, s1 } = $props();
	const a1 = $derived(await ask(1, s0));
</script>
<i>{a1}</i><Deep_1 v1={s1} />end
