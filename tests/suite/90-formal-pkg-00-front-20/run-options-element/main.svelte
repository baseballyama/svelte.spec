<svelte:options runes={false} />

<script>
	export let n = 1;
	let m;
	$: m = n + 1;
</script>

<button on:click={() => (n = 4)}>a</button>
<p>{m}</p>
