<svelte:options runes={true} />

<script>
	let { label } = $props();
	let n = $state(0);
</script>

<i>{label}{n}<button onclick={() => { n += 1 }}>+</button></i>
