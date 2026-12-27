<script>
	import { onDestroy } from 'svelte';
	import { show } from './host.js';

	let { ...rest } = $props();
	console.log('F10#0 script ' + show($host()));
	onDestroy(() => console.log('F10#1 teardown ' + show($host())));
	onDestroy(() => console.log('F10#2 teardown ' + show($host())));
</script>

<p onclick={(e) => (e.currentTarget.host = $host())}>F10 {show($host())}</p>
