<svelte:options runes={true} customRenderer="./z.js" />
<script>
	import { ask } from './record.js';
	import Deep_3 from './Deep_3.svelte';
	let { s0, s1 } = $props();
</script>
<i>{await ask(1, s0)}</i><Deep_3 v1={s1} />end
