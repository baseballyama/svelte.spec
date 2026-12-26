<svelte:options customRenderer="./a.js" />
<script>
	import Two from './Two.svelte';
	let { i } = $props();
</script>
{i}<Two i={i} />
