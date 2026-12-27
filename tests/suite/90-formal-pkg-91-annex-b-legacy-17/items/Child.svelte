<svelte:options runes={false} />

<script>
	let l = [{ n: 1 }, { n: 2 }];
</script>

{#each l as o}<p><slot v="c" {o} /></p>{/each}<button onclick={() => { l = [{ n: 3 }, { n: 2 }, { n: 4 }] }}>x</button>
