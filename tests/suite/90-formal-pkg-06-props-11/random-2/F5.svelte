<script>
	import { onMount } from 'svelte';
	import { show } from './host.js';

	let { ...rest } = $props();
	$effect(() => {
		console.log('F5#0 effect ' + show($host()));
		return () => console.log('F5#0 teardown ' + show($host()));
	});
	onMount(() => {
		console.log('F5#1 effect ' + show($host()));
	});
	$effect.pre(() => console.log('F5#2 script ' + show($host())));
</script>

<p onclick={(e) => (e.currentTarget.host = $host())}>F5 {show($host())}</p>
