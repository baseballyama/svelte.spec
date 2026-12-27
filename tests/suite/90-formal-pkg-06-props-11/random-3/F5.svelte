<script>
	import { onMount } from 'svelte';
	import { show } from './host.js';

	let { ...rest } = $props();
	onMount(() => {
		console.log('F5#0 effect ' + show($host()));
		return () => console.log('F5#0 teardown ' + show($host()));
	});
	console.log('F5#1 script ' + show($host()));
	$effect(() => {
		console.log('F5#2 effect ' + show($host()));
		return () => console.log('F5#2 teardown ' + show($host()));
	});
</script>

<p onclick={(e) => (e.currentTarget.host = $host())}>F5 {show($host())}</p>
