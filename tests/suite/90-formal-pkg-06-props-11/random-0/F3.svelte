<script>
	import { onMount } from 'svelte';
	import { show } from './host.js';

	let { ...rest } = $props();
	onMount(() => {
		console.log('F3#0 effect ' + show($host()));
	});
	$effect.pre(() => console.log('F3#1 script ' + show($host())));
	console.log('F3#2 script ' + show($host()));
	console.log('F3#3 script ' + show($host()));
</script>

<p onclick={(e) => (e.currentTarget.host = $host())}>F3 {show($host())}</p>
