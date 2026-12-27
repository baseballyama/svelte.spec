<script>
	import { onDestroy } from 'svelte';
	import { show } from './host.js';

	let { ...rest } = $props();
	console.log('F6#0 script ' + show($host()));
	onDestroy(() => console.log('F6#1 teardown ' + show($host())));
	onDestroy(() => console.log('F6#2 teardown ' + show($host())));
	console.log('F6#3 script ' + show($host()));
</script>

<p onclick={(e) => (e.currentTarget.host = $host())}>F6 {show($host())}</p>
