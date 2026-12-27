<script>
	import { show } from './host.js';
	import F7 from './F7.svelte';
	import F8 from './F8.svelte';

	let { ...rest } = $props();
	console.log('F6#0 script ' + show($host()));
	$effect.pre(() => console.log('F6#1 script ' + show($host())));
</script>

<p onclick={(e) => (e.currentTarget.host = $host())}>F6 {show($host())}</p>
<F7 p={rest.a} {...rest} x="1" />
<F8 {...rest} x="1" />
