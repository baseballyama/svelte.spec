<script>
	let deferred = $state(Promise.withResolvers());
</script>

<button onclick={() => (deferred = Promise.withResolvers())}>reset</button>
<button onclick={() => deferred.resolve('cool')}>a</button>
<button onclick={() => deferred.resolve('neat')}>b</button>

<output>
	<svelte:boundary>
		<p class={await deferred.promise}>hello</p>

		{#snippet pending()}
			<p>pending</p>
		{/snippet}
	</svelte:boundary>
</output>
