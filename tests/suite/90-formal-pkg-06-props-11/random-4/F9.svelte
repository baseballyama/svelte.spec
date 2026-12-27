<script>
	import { onDestroy, onMount } from 'svelte';
	import { show } from './host.js';

	let { ...rest } = $props();
	onMount(() => {
		console.log('F9#0 effect ' + show($host()));
		return () => console.log('F9#0 teardown ' + show($host()));
	});
	onDestroy(() => console.log('F9#1 teardown ' + show($host())));
	$effect.pre(() => console.log('F9#2 script ' + show($host())));
</script>

<p onclick={(e) => (e.currentTarget.host = $host())}>F9 {show($host())}</p>
