<script>
	import { onDestroy, onMount } from 'svelte';
	import { show } from './host.js';
	import F3 from './F3.svelte';
	import F4 from './F4.svelte';

	let { ...rest } = $props();
	onDestroy(() => console.log('F2#0 teardown ' + show($host())));
	onMount(() => {
		console.log('F2#1 effect ' + show($host()));
		return () => console.log('F2#1 teardown ' + show($host()));
	});
	$effect(() => {
		console.log('F2#2 effect ' + show($host()));
	});
</script>

<p onclick={(e) => (e.currentTarget.host = $host())}>F2 {show($host())}</p>
<F3 x="1" {...rest} />
<F4 x="1" {...rest} />
