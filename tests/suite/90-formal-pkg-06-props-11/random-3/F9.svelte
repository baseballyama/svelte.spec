<script>
	import { onMount } from 'svelte';
	import { show } from './host.js';
	import F10 from './F10.svelte';
	import F11 from './F11.svelte';

	let { ...rest } = $props();
	onMount(() => {
		console.log('F9#0 effect ' + show($host()));
		return () => console.log('F9#0 teardown ' + show($host()));
	});
	$effect(() => {
		console.log('F9#1 effect ' + show($host()));
		return () => console.log('F9#1 teardown ' + show($host()));
	});
	$effect(() => {
		console.log('F9#2 effect ' + show($host()));
	});
	onMount(() => {
		console.log('F9#3 effect ' + show($host()));
		return () => console.log('F9#3 teardown ' + show($host()));
	});
</script>

<p onclick={(e) => (e.currentTarget.host = $host())}>F9 {show($host())}</p>
<F10 p={rest.a} {...rest} x="1" />
<F11 x="1" {...rest} />
