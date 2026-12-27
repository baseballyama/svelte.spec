<script>
	import { onDestroy, onMount } from 'svelte';
	import { show } from './host.js';

	let { ...rest } = $props();
	console.log('D#0 script ' + show($host()));
	$effect.pre(() => console.log('D#1 script ' + show($host())));
	$effect(() => {
		console.log('D#2 effect ' + show($host()));
		return () => console.log('D#2 teardown ' + show($host()));
	});
	onMount(() => {
		console.log('D#3 effect ' + show($host()));
		return () => console.log('D#3 teardown ' + show($host()));
	});
	onDestroy(() => console.log('D#4 teardown ' + show($host())));
</script>

<p onclick={(e) => (e.currentTarget.host = $host())}>D {show($host())}</p>
