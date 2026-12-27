<script>
	import { onDestroy } from 'svelte';
	import { show } from './host.js';

	let { ...rest } = $props();
	console.log('F9#0 script ' + show($host()));
	$effect.pre(() => console.log('F9#1 script ' + show($host())));
	$effect(() => {
		console.log('F9#2 effect ' + show($host()));
	});
	onDestroy(() => console.log('F9#3 teardown ' + show($host())));
</script>

<p onclick={(e) => (e.currentTarget.host = $host())}>F9 {show($host())}</p>
