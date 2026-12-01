<script>
	import { getAbortSignal } from 'svelte';

	let n = $state(0);
	const answers = new Map();

	function load(value) {
		getAbortSignal().onabort = () => console.log(`aborted ${value}`);
		if (value === 0) return 0;
		const d = Promise.withResolvers();
		answers.set(value, d);
		return d.promise;
	}
</script>

<button onclick={() => n++}>increment</button>
<button onclick={() => answers.get(n - 1).reject(new Error('obsolete'))}>reject obsolete</button>
<button onclick={() => answers.get(n - 1).resolve(n - 1)}>resolve obsolete</button>
<button onclick={() => answers.get(n).resolve(n)}>resolve latest</button>

<output>
	<svelte:boundary>
		<p>{n}: {await load(n)}</p>

		{#snippet failed(error)}
			<p>failed: {error.message}</p>
		{/snippet}
	</svelte:boundary>
</output>
