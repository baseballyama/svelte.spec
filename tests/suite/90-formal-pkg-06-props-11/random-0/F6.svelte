<script>
	import { onMount } from 'svelte';
	import { show } from './host.js';

	let { ...rest } = $props();
	onMount(() => {
		console.log('F6#0 effect ' + show($host()));
		return () => console.log('F6#0 teardown ' + show($host()));
	});
	$effect(() => {
		console.log('F6#1 effect ' + show($host()));
		return () => console.log('F6#1 teardown ' + show($host()));
	});
	console.log('F6#2 script ' + show($host()));
	$effect.pre(() => console.log('F6#3 script ' + show($host())));
</script>

<p onclick={(e) => (e.currentTarget.host = $host())}>F6 {show($host())}</p>
