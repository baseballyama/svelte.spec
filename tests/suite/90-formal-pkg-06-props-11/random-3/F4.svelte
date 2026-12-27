<script>
	import { onDestroy } from 'svelte';
	import { show } from './host.js';
	import F5 from './F5.svelte';
	import F6 from './F6.svelte';

	let { ...rest } = $props();
	onDestroy(() => console.log('F4#0 teardown ' + show($host())));
	console.log('F4#1 script ' + show($host()));
	onDestroy(() => console.log('F4#2 teardown ' + show($host())));
</script>

<p onclick={(e) => (e.currentTarget.host = $host())}>F4 {show($host())}</p>
<F5 p={rest.a} {...rest} x="1" />
<F6 x="1" {...rest} p={rest.a} />
