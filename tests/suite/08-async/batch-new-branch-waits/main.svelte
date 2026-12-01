<script>
	let show = $state(false);
	let n = $state(0);
	const resolvers = [];

	function slow(value) {
		return new Promise((f) => resolvers.push(() => f(value)));
	}
</script>

<button onclick={() => { show = !show; n++; }}>toggle</button>
<button onclick={() => resolvers.shift()?.()}>shift</button>

<output>
	<span>{n}</span>
	<svelte:boundary>
		{#if show}
			<p>new {await slow('x')}</p>
		{:else}
			<p>old</p>
		{/if}

		{#snippet pending()}
			<p>loading</p>
		{/snippet}
	</svelte:boundary>
</output>
