<script>
	let x = $state(1), v = $state(1), w = $state(2);
	let list = $state([{ a: 1, b: [1, 2, 3] }]);
	let p = Promise.resolve(1);
</script>

{#if v}a{:else if w}b{ :else}c{ /if}
{#each list as item}{item.a}{
:else}b{	/each}
{#key v}a{ /key}
{#await p}a{ :then}b{ :catch}c{ /await}
{#await p then r}{r}{ /await}
