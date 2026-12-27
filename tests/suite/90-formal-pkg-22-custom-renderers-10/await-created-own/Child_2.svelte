<svelte:options runes={true} />
<script>
	import { ask } from './record.js';
	import Deep_2 from './Deep_2.svelte';
	let { s0, s1 } = $props();
</script>
<i>{await ask(1, s0)}</i><Deep_2 v1={s1} />end
