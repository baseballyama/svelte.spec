<script>
	import { run } from 'svelte/legacy';
	let count = $state(0);
	run(() => {
		console.log('run', count);
		if (count % 2 === 1) count += 1;
	});
</script>

<button onclick={() => count++}>{count}</button>
