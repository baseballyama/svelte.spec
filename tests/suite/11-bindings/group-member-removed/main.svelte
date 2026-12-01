<script>
	let selected = $state([]);
	let show = $state(true);
</script>

{#if show}
	<input type="checkbox" bind:group={selected} value="a" />
{/if}
<input type="checkbox" bind:group={selected} value="b" />
<button onclick={() => (show = false)}>hide</button>
<output>{JSON.stringify(selected)}</output>
