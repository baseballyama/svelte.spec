<script>
	import { flushSync } from 'svelte';

	// a flush whose user effect calls flushSync() while a pre effect invalidates itself
	let count = $state(0);
	$effect.pre(() => {
		if (count < 3) count++;
	});
	$effect(() => {
		flushSync();
	});

	// later updates of a derived that has dropped a dependency
	let useA = $state(true);
	let a = $state(0);
	let b = $state(0);
	const d = $derived.by(() => {
		console.log('evaluate');
		return useA ? a : b;
	});
	$effect(() => {
		console.log('effect ' + d);
	});
</script>

<p>{count}</p>
<button onclick={() => (useA = false)}>use b</button>
<button onclick={() => a++}>a</button>
<button onclick={() => b++}>b</button>
