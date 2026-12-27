<script>
	import { onMount } from 'svelte';
	import { show } from './host.js';

	let { ...rest } = $props();
	onMount(() => {
		console.log('F13#0 effect ' + show($host()));
		return () => console.log('F13#0 teardown ' + show($host()));
	});
	$effect.pre(() => console.log('F13#1 script ' + show($host())));
	onMount(() => {
		console.log('F13#2 effect ' + show($host()));
		return () => console.log('F13#2 teardown ' + show($host()));
	});
</script>

<p onclick={(e) => (e.currentTarget.host = $host())}>F13 {show($host())}</p>
