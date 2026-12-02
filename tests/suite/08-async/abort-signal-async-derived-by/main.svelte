<script>
	import { getAbortSignal } from 'svelte';

	let count = $state(0);

	let delayed = $derived.by(async () => {
		const c = count;
		const signal = getAbortSignal();
		await new Promise((f) => setTimeout(f));
		if (signal.aborted) console.log(`aborted ${c} ${signal.reason instanceof Error}`);
		return c;
	});
</script>

<button
	onclick={async () => {
		count += 1;
		await Promise.resolve();
		count += 1;
	}}
>increment</button>

{#await delayed}
	<p>loading</p>
{:then value}
	<p>{value}</p>
{/await}
