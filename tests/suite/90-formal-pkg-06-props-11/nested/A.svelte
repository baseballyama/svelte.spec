<script>
	import { onDestroy } from 'svelte';
	import { show } from './host.js';

	let { ...rest } = $props();
	console.log('A#0 script ' + show($host()));
	$effect(() => {
		console.log('A#1 effect ' + show($host()));
		return () => console.log('A#1 teardown ' + show($host()));
	});
	onDestroy(() => console.log('A#2 teardown ' + show($host())));
</script>

<p onclick={(e) => (e.currentTarget.host = $host())}>A {show($host())}</p>
