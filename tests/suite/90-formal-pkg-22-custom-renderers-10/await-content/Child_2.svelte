<svelte:options runes={true} />
<script>
	import Deep_2 from './Deep_2.svelte';
	let { v3, v1 } = $props();
</script>
<b>{v3}</b><Deep_2 v1={v1} />
