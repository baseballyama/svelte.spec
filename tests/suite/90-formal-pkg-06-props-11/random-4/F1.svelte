<script>
	import { onMount } from 'svelte';
	import { show } from './host.js';

	let { ...rest } = $props();
	onMount(() => {
		console.log('F1#0 effect ' + show($host()));
	});
	onMount(() => {
		console.log('F1#1 effect ' + show($host()));
		return () => console.log('F1#1 teardown ' + show($host()));
	});
</script>

<p onclick={(e) => (e.currentTarget.host = $host())}>F1 {show($host())}</p>
