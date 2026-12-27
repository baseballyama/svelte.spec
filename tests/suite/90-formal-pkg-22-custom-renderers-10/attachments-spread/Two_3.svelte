<svelte:options runes={true} customRenderer="./z.js" />
<script>
	import { attachment } from './record.js';
	import Deep_3 from './Deep_3.svelte';
	let { m = $bindable('d') } = $props();
</script>
<Deep_3 k={m} {@attach attachment('third', m)} />
