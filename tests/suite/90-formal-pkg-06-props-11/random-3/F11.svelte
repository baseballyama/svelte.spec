<script>
	import { onMount } from 'svelte';
	import { show } from './host.js';

	let { ...rest } = $props();
	$effect.pre(() => console.log('F11#0 script ' + show($host())));
	onMount(() => {
		console.log('F11#1 effect ' + show($host()));
	});
</script>

<p onclick={(e) => (e.currentTarget.host = $host())}>F11 {show($host())}</p>
