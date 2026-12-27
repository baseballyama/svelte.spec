<script>
	import { onDestroy } from 'svelte';
	import { show } from './host.js';

	let { ...rest } = $props();
	console.log('D#0 script ' + show($host()));
	$effect(() => {
		console.log('D#1 effect ' + show($host()));
		return () => console.log('D#1 teardown ' + show($host()));
	});
	onDestroy(() => console.log('D#2 teardown ' + show($host())));
</script>

<p onclick={(e) => (e.currentTarget.host = $host())}>D {show($host())}</p>
