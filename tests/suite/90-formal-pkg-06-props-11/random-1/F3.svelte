<script>
	import { onDestroy, onMount } from 'svelte';
	import { show } from './host.js';

	let { ...rest } = $props();
	$effect.pre(() => console.log('F3#0 script ' + show($host())));
	console.log('F3#1 script ' + show($host()));
	onDestroy(() => console.log('F3#2 teardown ' + show($host())));
	onMount(() => {
		console.log('F3#3 effect ' + show($host()));
		return () => console.log('F3#3 teardown ' + show($host()));
	});
</script>

<p onclick={(e) => (e.currentTarget.host = $host())}>F3 {show($host())}</p>
