<script>
	import { getAbortSignal } from 'svelte';

	let count = $state(0);

	$effect(() => {
		const value = count;
		getAbortSignal().addEventListener('abort', () => console.log(`aborted ${value}`));
	});

	let doubled = $derived.by(() => {
		const value = count * 2;
		getAbortSignal().addEventListener('abort', () => console.log(`derived aborted ${value}`));
		return value;
	});
</script>

<button onclick={() => count++}>{doubled}</button>
