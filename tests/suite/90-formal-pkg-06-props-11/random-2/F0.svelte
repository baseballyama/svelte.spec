<script>
	import { onMount } from 'svelte';
	import { show } from './host.js';
	import F1 from './F1.svelte';

	let { ...rest } = $props();
	$effect.pre(() => console.log('F0#0 script ' + show($host())));
	onMount(() => {
		console.log('F0#1 effect ' + show($host()));
		return () => console.log('F0#1 teardown ' + show($host()));
	});
	$effect(() => {
		console.log('F0#2 effect ' + show($host()));
		return () => console.log('F0#2 teardown ' + show($host()));
	});
	onMount(() => {
		console.log('F0#3 effect ' + show($host()));
		return () => console.log('F0#3 teardown ' + show($host()));
	});
</script>

<p onclick={(e) => (e.currentTarget.host = $host())}>F0 {show($host())}</p>
<F1 {...rest} x="1" />
