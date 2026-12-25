<script>
	let x = 1, v = 1, w = 2;
	let list = [{ a: 1, b: [1, 2, 3] }];
	let p = Promise.resolve(1);
</script>

{#if v}a{:else if w}b{ :else}c{ /if}
{#each list as item}{item.a}{
:else}b{	/each}
{#key v}a{ /key}
{#await p}a{ :then}b{ :catch}c{ /await}
{#await p then r}{r}{ /await}
{ #if v}a{
:else if w}b{/if}
{ #key v}a{/key}
{ #await p}a{ :then r}{r}{ :catch e}{e}{/await}
