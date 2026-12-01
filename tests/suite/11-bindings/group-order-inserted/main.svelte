<script>
	let selected = $state([]);
	let show = $state(false);
</script>

{#if show}
	<input type="checkbox" bind:group={selected} value="a" />
{/if}
<input type="checkbox" bind:group={selected} value="b" />
<button onclick={() => (show = true)}>show</button>
<output>{JSON.stringify(selected)}</output>
