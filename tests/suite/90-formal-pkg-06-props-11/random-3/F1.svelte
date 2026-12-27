<script>
	import { onDestroy } from 'svelte';
	import { show } from './host.js';
	import F2 from './F2.svelte';
	import F3 from './F3.svelte';

	let { ...rest } = $props();
	console.log('F1#0 script ' + show($host()));
	$effect(() => {
		console.log('F1#1 effect ' + show($host()));
	});
	onDestroy(() => console.log('F1#2 teardown ' + show($host())));
	$effect(() => {
		console.log('F1#3 effect ' + show($host()));
	});
</script>

<p onclick={(e) => (e.currentTarget.host = $host())}>F1 {show($host())}</p>
<F2 p={rest.a} {...rest} x="1" />
<F3 {...rest} x="1" />
