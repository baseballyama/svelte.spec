<script>
	let value = $state(0);
	const queue = [];

	function push(value) {
		const { promise, resolve } = Promise.withResolvers();
		queue.push(() => resolve(value));
		return promise;
	}
</script>

<button onclick={() => value++}>increment</button>
<button onclick={() => queue.shift()?.()}>shift</button>

<svelte:boundary>
	<svelte:boundary>
		<p>{await push(value)}</p>
		<p>{await push(value)}</p>
		<p>{await push(value)}</p>
		<span>inner {$effect.pending()}</span>
	</svelte:boundary>
	<span>outer {$effect.pending()}</span>

	{#snippet pending()}
		<p>loading</p>
	{/snippet}
</svelte:boundary>
