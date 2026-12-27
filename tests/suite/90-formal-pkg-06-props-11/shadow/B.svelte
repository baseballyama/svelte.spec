<script>
	import { onDestroy } from 'svelte';
	import { show } from './host.js';

	let { ...rest } = $props();
	console.log('B#0 script ' + show($host()));
	$effect(() => {
		console.log('B#1 effect ' + show($host()));
		return () => console.log('B#1 teardown ' + show($host()));
	});
	onDestroy(() => console.log('B#2 teardown ' + show($host())));
</script>

<p onclick={(e) => (e.currentTarget.host = $host())}>B {show($host())}</p>
