<script>
	import { onDestroy } from 'svelte';
	import { show } from './host.js';

	let { ...rest } = $props();
	console.log('E#0 script ' + show($host()));
	$effect(() => {
		console.log('E#1 effect ' + show($host()));
		return () => console.log('E#1 teardown ' + show($host()));
	});
	onDestroy(() => console.log('E#2 teardown ' + show($host())));
</script>

<p onclick={(e) => (e.currentTarget.host = $host())}>E {show($host())}</p>
