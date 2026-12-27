<script>
	import { onDestroy } from 'svelte';
	import { show } from './host.js';

	let { ...rest } = $props();
	$effect(() => {
		console.log('F12#0 effect ' + show($host()));
		return () => console.log('F12#0 teardown ' + show($host()));
	});
	onDestroy(() => console.log('F12#1 teardown ' + show($host())));
	$effect(() => {
		console.log('F12#2 effect ' + show($host()));
		return () => console.log('F12#2 teardown ' + show($host()));
	});
	onDestroy(() => console.log('F12#3 teardown ' + show($host())));
</script>

<p onclick={(e) => (e.currentTarget.host = $host())}>F12 {show($host())}</p>
