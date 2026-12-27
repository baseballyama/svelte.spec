<script>
	import { onDestroy } from 'svelte';
	import { show } from './host.js';

	let { ...rest } = $props();
	console.log('C#0 script ' + show($host()));
	$effect(() => {
		console.log('C#1 effect ' + show($host()));
		return () => console.log('C#1 teardown ' + show($host()));
	});
	onDestroy(() => console.log('C#2 teardown ' + show($host())));
</script>

<p onclick={(e) => (e.currentTarget.host = $host())}>C {show($host())}</p>
