<svelte:options runes={true} customRenderer="./z.js" />
<script>
	import { attachment } from './record.js';
	import Deep_4 from './Deep_4.svelte';
	let { m = $bindable('d') } = $props();
</script>
<Deep_4 k={m} {@attach attachment('third', m)} />
