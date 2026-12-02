<script>
	let deferred = $state(Promise.withResolvers());
</script>

<button onclick={() => (deferred = Promise.withResolvers())}>reset</button>
<button onclick={() => deferred.resolve('hello')}>a</button>
<button onclick={() => deferred.resolve('wheee')}>b</button>

<output>
	<svelte:boundary>
		{#snippet hello(message)}
			<h1>{message}</h1>
		{/snippet}

		{@render hello(await deferred.promise)}

		{#snippet pending()}
			<p>pending</p>
		{/snippet}
	</svelte:boundary>
</output>
