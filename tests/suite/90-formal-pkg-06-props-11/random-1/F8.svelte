<script>
	import { onMount } from 'svelte';
	import { show } from './host.js';

	let { ...rest } = $props();
	onMount(() => {
		console.log('F8#0 effect ' + show($host()));
		return () => console.log('F8#0 teardown ' + show($host()));
	});
	onMount(() => {
		console.log('F8#1 effect ' + show($host()));
	});
</script>

<p onclick={(e) => (e.currentTarget.host = $host())}>F8 {show($host())}</p>
