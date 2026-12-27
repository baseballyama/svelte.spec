<script>
	import { onDestroy, onMount } from 'svelte';
	import { show } from './host.js';

	let { ...rest } = $props();
	console.log('C#0 script ' + show($host()));
	$effect.pre(() => console.log('C#1 script ' + show($host())));
	$effect(() => {
		console.log('C#2 effect ' + show($host()));
		return () => console.log('C#2 teardown ' + show($host()));
	});
	onMount(() => {
		console.log('C#3 effect ' + show($host()));
		return () => console.log('C#3 teardown ' + show($host()));
	});
	onDestroy(() => console.log('C#4 teardown ' + show($host())));
</script>

<p onclick={(e) => (e.currentTarget.host = $host())}>C {show($host())}</p>
