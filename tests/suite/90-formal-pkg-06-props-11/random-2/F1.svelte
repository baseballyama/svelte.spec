<script>
	import { onDestroy } from 'svelte';
	import { show } from './host.js';
	import F2 from './F2.svelte';
	import F3 from './F3.svelte';

	let { ...rest } = $props();
	$effect(() => {
		console.log('F1#0 effect ' + show($host()));
	});
	console.log('F1#1 script ' + show($host()));
	onDestroy(() => console.log('F1#2 teardown ' + show($host())));
</script>

<p onclick={(e) => (e.currentTarget.host = $host())}>F1 {show($host())}</p>
<F2 p={rest.a} {...rest} x="1" />
<F3 x="1" {...rest} />
