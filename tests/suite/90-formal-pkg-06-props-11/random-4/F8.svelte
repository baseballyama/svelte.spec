<script>
	import { onDestroy, onMount } from 'svelte';
	import { show } from './host.js';
	import F10 from './F10.svelte';
	import F9 from './F9.svelte';

	let { ...rest } = $props();
	onDestroy(() => console.log('F8#0 teardown ' + show($host())));
	onMount(() => {
		console.log('F8#1 effect ' + show($host()));
	});
	console.log('F8#2 script ' + show($host()));
	$effect.pre(() => console.log('F8#3 script ' + show($host())));
</script>

<p onclick={(e) => (e.currentTarget.host = $host())}>F8 {show($host())}</p>
<F9 x="1" {...rest} />
<F10 {...rest} x="1" />
