<script>
	export let tag = 'b';
	let n = 1;
</script>

<button on:click={() => (tag = 'i')}>a</button>
<svelte:element this={tag} data-tag />
<button on:click={() => (n = 2)}>b</button>
<p>{tag + n}</p>
