<script>
	let deferred = $state(Promise.withResolvers());
</script>

<button onclick={() => (deferred = Promise.withResolvers())}>reset</button>
<button onclick={() => deferred.resolve('h1')}>a</button>
<button onclick={() => deferred.resolve('h2')}>b</button>

<output>
	<svelte:boundary>
		<svelte:element this={await deferred.promise}>hello</svelte:element>

		{#snippet pending()}
			<p>pending</p>
		{/snippet}
	</svelte:boundary>
</output>
