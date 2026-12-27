<svelte:options runes={true} />

<script>
	let l = $state([1, 2]);
</script>

<p><slot /></p><slot />{#each l as x}<li>{x}<slot /></li>{/each}<button onclick={() => { l = [1, 2, 3] }}>more</button><button onclick={() => { l = [5] }}>less</button>
