<script>
	import { onDestroy } from 'svelte';
	import { show } from './host.js';
	import F9 from './F9.svelte';

	let { ...rest } = $props();
	$effect(() => {
		console.log('F8#0 effect ' + show($host()));
	});
	console.log('F8#1 script ' + show($host()));
	onDestroy(() => console.log('F8#2 teardown ' + show($host())));
	$effect(() => {
		console.log('F8#3 effect ' + show($host()));
	});
</script>

<p onclick={(e) => (e.currentTarget.host = $host())}>F8 {show($host())}</p>
<F9 x="1" />
