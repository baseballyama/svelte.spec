<script>
	import { flushSync } from 'svelte';
	let show = $state(false);
	let x = $state(0);
	$effect(() => {
		if (!show) return;
		console.log('run ' + x);
		if (x === 0) {
			x = 1;
			flushSync();
		}
	});
</script>

<button onclick={() => (show = true)}>go</button>
<button onclick={() => (show = false)}>hide</button>
<p>{x}</p>
