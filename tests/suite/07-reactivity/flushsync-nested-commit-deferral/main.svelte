<script>
	import { flushSync } from 'svelte';
	let go = $state(0);
	let x = $state(0);
	$effect(() => {
		if (go) {
			flushSync();
			x = go;
			console.log('first');
		}
	});
	$effect(() => {
		x;
		console.log('second ' + x);
	});
	$effect(() => {
		go;
		console.log('third');
	});
</script>

<button onclick={() => (go = 1)}>go</button>
