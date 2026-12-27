<script>
	import { onDestroy } from 'svelte';
	import { show } from './host.js';
	import F2 from './F2.svelte';

	let { ...rest } = $props();
	onDestroy(() => console.log('F1#0 teardown ' + show($host())));
	onDestroy(() => console.log('F1#1 teardown ' + show($host())));
	$effect(() => {
		console.log('F1#2 effect ' + show($host()));
		return () => console.log('F1#2 teardown ' + show($host()));
	});
	$effect.pre(() => console.log('F1#3 script ' + show($host())));
</script>

<p onclick={(e) => (e.currentTarget.host = $host())}>F1 {show($host())}</p>
<F2 {...rest} x="1" />
