<script>
	import { onDestroy, onMount } from 'svelte';
	import { show } from './host.js';

	let { ...rest } = $props();
	onMount(() => {
		console.log('F4#0 effect ' + show($host()));
	});
	$effect.pre(() => console.log('F4#1 script ' + show($host())));
	onDestroy(() => console.log('F4#2 teardown ' + show($host())));
</script>

<p onclick={(e) => (e.currentTarget.host = $host())}>F4 {show($host())}</p>
