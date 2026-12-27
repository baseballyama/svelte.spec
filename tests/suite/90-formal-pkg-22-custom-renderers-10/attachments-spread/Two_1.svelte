<svelte:options runes={true} customRenderer="./a.js" />
<script>
	import { attachment } from './record.js';
	import Deep_1 from './Deep_1.svelte';
	let { m = $bindable('d') } = $props();
</script>
<Deep_1 k={m} {@attach attachment('third', m)} />
