<svelte:options runes={true} />
<script>
	import { attachment } from './record.js';
	import Deep_0 from './Deep_0.svelte';
	let { m = $bindable('d') } = $props();
</script>
<Deep_0 k={m} {@attach attachment('third', m)} />
