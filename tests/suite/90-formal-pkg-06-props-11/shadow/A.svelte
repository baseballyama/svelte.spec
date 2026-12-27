<script>
	import { onDestroy, onMount } from 'svelte';
	import { show } from './host.js';
	import B from './B.svelte';

	let { ...rest } = $props();
	console.log('A#0 script ' + show($host()));
	$effect.pre(() => console.log('A#1 script ' + show($host())));
	$effect(() => {
		console.log('A#2 effect ' + show($host()));
		return () => console.log('A#2 teardown ' + show($host()));
	});
	onMount(() => {
		console.log('A#3 effect ' + show($host()));
		return () => console.log('A#3 teardown ' + show($host()));
	});
	onDestroy(() => console.log('A#4 teardown ' + show($host())));
</script>

<p onclick={(e) => (e.currentTarget.host = $host())}>A {show($host())}</p>
<B {...rest} />
