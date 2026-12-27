<svelte:options customElement={{ tag: 'ce-f-p0611-nested-0' }} />

<script>
	import { onDestroy } from 'svelte';
	import { show } from './host.js';
	import A from './A.svelte';

	let { ...rest } = $props();
	console.log('R0#0 script ' + show($host()));
	$effect(() => {
		console.log('R0#1 effect ' + show($host()));
		return () => console.log('R0#1 teardown ' + show($host()));
	});
	onDestroy(() => console.log('R0#2 teardown ' + show($host())));
</script>

<p onclick={(e) => (e.currentTarget.host = $host())}>R0 {show($host())}</p>
<A {...rest} />
<ce-f-p0611-nested-1 data-el="1"></ce-f-p0611-nested-1>
