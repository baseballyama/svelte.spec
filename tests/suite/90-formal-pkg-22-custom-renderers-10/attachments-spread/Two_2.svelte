<svelte:options runes={true} />
<script>
	import { attachment } from './record.js';
	import Deep_2 from './Deep_2.svelte';
	let { m = $bindable('d') } = $props();
</script>
<Deep_2 k={m} {@attach attachment('third', m)} />
