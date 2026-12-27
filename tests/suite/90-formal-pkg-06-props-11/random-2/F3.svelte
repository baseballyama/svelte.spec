<script>
	import { onMount } from 'svelte';
	import { show } from './host.js';

	let { ...rest } = $props();
	$effect(() => {
		console.log('F3#0 effect ' + show($host()));
	});
	onMount(() => {
		console.log('F3#1 effect ' + show($host()));
		return () => console.log('F3#1 teardown ' + show($host()));
	});
	onMount(() => {
		console.log('F3#2 effect ' + show($host()));
	});
</script>

<p onclick={(e) => (e.currentTarget.host = $host())}>F3 {show($host())}</p>
