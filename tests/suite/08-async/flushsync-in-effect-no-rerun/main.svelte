<script>
	import { flushSync } from 'svelte';
	let count = $state(0);
	let other = $state(0);

	// reads only `count`
	$effect(() => {
		console.log(`run ${count}`);
		if (count > 0) {
			other = count;
			flushSync();
		}
	});
</script>

<button onclick={() => count++}>go</button>
<p>{other}</p>
