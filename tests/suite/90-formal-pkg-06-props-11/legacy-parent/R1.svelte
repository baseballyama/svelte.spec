<svelte:options customElement={{ tag: 'ce-f-p0611-legacy-parent-1', shadow: 'none' }} />

<script>
	import { onDestroy } from 'svelte';
	import { show } from './host.js';
	import C from './C.svelte';
	import L from './L.svelte';

	let { ...rest } = $props();
	console.log('R1#0 script ' + show($host()));
	$effect(() => {
		console.log('R1#1 effect ' + show($host()));
		return () => console.log('R1#1 teardown ' + show($host()));
	});
	onDestroy(() => console.log('R1#2 teardown ' + show($host())));
</script>

<p onclick={(e) => (e.currentTarget.host = $host())}>R1 {show($host())}</p>
<L {...rest} />
<C {...rest} b="1" />
