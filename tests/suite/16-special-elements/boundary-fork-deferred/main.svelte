<script>
	import { fork } from 'svelte';

	let n = $state(0);
	let current_fork;
	const resolvers = new Map();

	function create_promise(key) {
		const deferred = Promise.withResolvers();
		resolvers.set(key, deferred.resolve);
		return deferred.promise;
	}

	function boom(message) {
		throw new Error(message);
	}
</script>

<button onclick={() => (current_fork = fork(() => n++))}>fork</button>
<button onclick={() => resolvers.get(1)?.()}>settle</button>
<button onclick={() => current_fork?.discard()}>discard</button>
<button onclick={() => current_fork?.commit()}>commit</button>

<output>
	<svelte:boundary onerror={(e) => console.log('onerror ' + e.message)}>
		{#await create_promise(n)}
			<p>loading</p>
		{:then}
			<p>{boom('then')}</p>
		{/await}
		{#snippet failed(error)}
			<p>failed: {error.message}</p>
		{/snippet}
	</svelte:boundary>
</output>
