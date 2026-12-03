<script>
	let { xs, p, k, a, b } = $props();
</script>

{#each xs as x}<img src="a" />{:else}<img src="b" />{/each}
{#await p}<img src="c" />{:then v}<img src="d" />{:catch e}<img src="e" />{/await}
{#key k}<img src="f" />{/key}
{#if a}{:else if b}<img src="g" />{:else}<img src="h" />{/if}
<math><mi accesskey="m">x</mi></math>
