<script>
	import { onMount } from 'svelte';
	import { show } from './host.js';
	import F8 from './F8.svelte';
	import F9 from './F9.svelte';

	let { ...rest } = $props();
	$effect.pre(() => console.log('F7#0 script ' + show($host())));
	$effect.pre(() => console.log('F7#1 script ' + show($host())));
	console.log('F7#2 script ' + show($host()));
	onMount(() => {
		console.log('F7#3 effect ' + show($host()));
	});
</script>

<p onclick={(e) => (e.currentTarget.host = $host())}>F7 {show($host())}</p>
<F8 p={rest.a} {...rest} x="1" />
<F9 x="1" {...rest} p={rest.a} />
