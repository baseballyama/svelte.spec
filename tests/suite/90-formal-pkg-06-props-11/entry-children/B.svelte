<script>
	import { onDestroy, onMount } from 'svelte';
	import { show } from './host.js';

	let { ...rest } = $props();
	console.log('B#0 script ' + show($host()));
	$effect.pre(() => console.log('B#1 script ' + show($host())));
	$effect(() => {
		console.log('B#2 effect ' + show($host()));
		return () => console.log('B#2 teardown ' + show($host()));
	});
	onMount(() => {
		console.log('B#3 effect ' + show($host()));
		return () => console.log('B#3 teardown ' + show($host()));
	});
	onDestroy(() => console.log('B#4 teardown ' + show($host())));
</script>

<p onclick={(e) => (e.currentTarget.host = $host())}>B {show($host())}</p>
