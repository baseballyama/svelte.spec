<script>
	let deferred = $state(Promise.withResolvers());
</script>

<button onclick={() => (deferred = Promise.withResolvers())}>reset</button>
<button onclick={() => deferred.resolve('<b>x</b>')}>a</button>
<button onclick={() => deferred.resolve('<i>y</i>')}>b</button>

<output>
	<svelte:boundary>
		<div>{@html await deferred.promise}</div>

		{#snippet pending()}
			<p>pending</p>
		{/snippet}
	</svelte:boundary>
</output>
