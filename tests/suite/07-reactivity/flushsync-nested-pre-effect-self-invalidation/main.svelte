<script>
	import { flushSync } from 'svelte';

	let count = $state(1);

	$effect(() => {
		flushSync();
	});

	$effect.pre(() => {
		console.log(count);
		if (count < 4) count++;
	});
</script>

<p>{count}</p>
