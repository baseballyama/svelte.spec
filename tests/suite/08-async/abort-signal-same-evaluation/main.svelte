<script>
	import { getAbortSignal } from 'svelte';

	let count = $state(0);
	let previous = null;

	$effect(() => {
		count;
		const a = getAbortSignal();
		const b = getAbortSignal();
		console.log(`same ${a === b} new ${a !== previous} aborted ${a.aborted}`);
		previous = a;
	});
</script>

<button onclick={() => count++}>increment</button>
