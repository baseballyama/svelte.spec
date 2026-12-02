<script>
	let picked = $state([]);
	let hidden = $state(false);
</script>

<button onclick={() => (hidden = !hidden)}>toggle</button>
<input type="checkbox" bind:group={picked} value="a" />
{#if !hidden}
	<input type="checkbox" bind:group={picked} value="b" />
{/if}
<input class="other" />
<button onclick={() => (picked = ['a', 'b'])}>ab</button>
<output>{JSON.stringify(picked)}</output>
