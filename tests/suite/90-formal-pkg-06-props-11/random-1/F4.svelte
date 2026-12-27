<script>
	import { show } from './host.js';
	import F5 from './F5.svelte';

	let { ...rest } = $props();
	$effect.pre(() => console.log('F4#0 script ' + show($host())));
	console.log('F4#1 script ' + show($host()));
</script>

<p onclick={(e) => (e.currentTarget.host = $host())}>F4 {show($host())}</p>
<F5 {...rest} x="1" />
