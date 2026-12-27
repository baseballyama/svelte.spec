<svelte:options customElement={{ tag: 'ce-f-p0611-entry-and-element', shadow: 'none' }} />

<script>
	import { onDestroy, onMount } from 'svelte';
	import { show } from './host.js';
	import A from './A.svelte';

	let { ...rest } = $props();
	console.log('R0#0 script ' + show($host()));
	$effect.pre(() => console.log('R0#1 script ' + show($host())));
	$effect(() => {
		console.log('R0#2 effect ' + show($host()));
		return () => console.log('R0#2 teardown ' + show($host()));
	});
	onMount(() => {
		console.log('R0#3 effect ' + show($host()));
		return () => console.log('R0#3 teardown ' + show($host()));
	});
	onDestroy(() => console.log('R0#4 teardown ' + show($host())));
</script>

<p onclick={(e) => (e.currentTarget.host = $host())}>R0 {show($host())}</p>
<A {...rest} />
