<script>
	import { fork } from 'svelte';

	let count = $state(0);

	$effect(() => {
		fork(() => {
			count += 1;
		});
	});
</script>

<p>{count}</p>
