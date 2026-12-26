<script>
	import { run } from 'svelte/legacy';

	let count = $state(0);
	run(() => {
		if (count % 2 === 1) count += 1;
	});
</script>

<button onclick={() => count++}>{count}</button>
