<script>
	import { onDestroy } from 'svelte';
	import { show } from './host.js';

	let { ...rest } = $props();
	$effect.pre(() => console.log('F13#0 script ' + show($host())));
	onDestroy(() => console.log('F13#1 teardown ' + show($host())));
	$effect.pre(() => console.log('F13#2 script ' + show($host())));
	console.log('F13#3 script ' + show($host()));
</script>

<p onclick={(e) => (e.currentTarget.host = $host())}>F13 {show($host())}</p>
