<script>
	import { onDestroy, onMount } from 'svelte';
	import { show } from './host.js';

	let { ...rest } = $props();
	$effect.pre(() => console.log('F12#0 script ' + show($host())));
	onDestroy(() => console.log('F12#1 teardown ' + show($host())));
	onMount(() => {
		console.log('F12#2 effect ' + show($host()));
	});
</script>

<p onclick={(e) => (e.currentTarget.host = $host())}>F12 {show($host())}</p>
