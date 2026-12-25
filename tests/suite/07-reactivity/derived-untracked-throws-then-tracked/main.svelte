<script>
	import { untrack } from 'svelte';

	let count = $state(0);
	const throwing = $derived.by(() => {
		throw new Error(String(count));
	});

	$effect(() => {
		try {
			untrack(() => throwing);
		} catch {
			console.log(count);
		}
	});
</script>

<button onclick={() => count++}>increment</button>
