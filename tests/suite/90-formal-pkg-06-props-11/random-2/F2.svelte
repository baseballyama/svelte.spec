<script>
	import { onDestroy } from 'svelte';
	import { show } from './host.js';

	let { ...rest } = $props();
	console.log('F2#0 script ' + show($host()));
	$effect.pre(() => console.log('F2#1 script ' + show($host())));
	onDestroy(() => console.log('F2#2 teardown ' + show($host())));
	console.log('F2#3 script ' + show($host()));
</script>

<p onclick={(e) => (e.currentTarget.host = $host())}>F2 {show($host())}</p>
