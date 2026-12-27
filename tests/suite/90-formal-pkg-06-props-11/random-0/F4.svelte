<script>
	import { onMount } from 'svelte';
	import { show } from './host.js';
	import F5 from './F5.svelte';

	let { ...rest } = $props();
	onMount(() => {
		console.log('F4#0 effect ' + show($host()));
	});
	onMount(() => {
		console.log('F4#1 effect ' + show($host()));
		return () => console.log('F4#1 teardown ' + show($host()));
	});
</script>

<p onclick={(e) => (e.currentTarget.host = $host())}>F4 {show($host())}</p>
<F5 x="1" {...rest} p={rest.a} />
