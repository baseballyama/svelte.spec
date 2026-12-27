<script>
	import { onDestroy } from 'svelte';
	import { show } from './host.js';

	let { ...rest } = $props();
	console.log('F7#0 script ' + show($host()));
	onDestroy(() => console.log('F7#1 teardown ' + show($host())));
	$effect.pre(() => console.log('F7#2 script ' + show($host())));
	console.log('F7#3 script ' + show($host()));
</script>

<p onclick={(e) => (e.currentTarget.host = $host())}>F7 {show($host())}</p>
