<script>
	import { onDestroy } from 'svelte';
	import { show } from './host.js';

	let { ...rest } = $props();
	onDestroy(() => console.log('F9#0 teardown ' + show($host())));
	$effect(() => {
		console.log('F9#1 effect ' + show($host()));
	});
</script>

<p onclick={(e) => (e.currentTarget.host = $host())}>F9 {show($host())}</p>
