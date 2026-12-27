<script>
	import { onDestroy } from 'svelte';
	import { show } from './host.js';

	let { ...rest } = $props();
	$effect(() => {
		console.log('F2#0 effect ' + show($host()));
		return () => console.log('F2#0 teardown ' + show($host()));
	});
	onDestroy(() => console.log('F2#1 teardown ' + show($host())));
	$effect(() => {
		console.log('F2#2 effect ' + show($host()));
		return () => console.log('F2#2 teardown ' + show($host()));
	});
	$effect(() => {
		console.log('F2#3 effect ' + show($host()));
		return () => console.log('F2#3 teardown ' + show($host()));
	});
</script>

<p onclick={(e) => (e.currentTarget.host = $host())}>F2 {show($host())}</p>
