<script>
	import { show } from './host.js';

	let { ...rest } = $props();
	console.log('F4#0 script ' + show($host()));
	$effect.pre(() => console.log('F4#1 script ' + show($host())));
	$effect(() => {
		console.log('F4#2 effect ' + show($host()));
	});
	$effect.pre(() => console.log('F4#3 script ' + show($host())));
</script>

<p onclick={(e) => (e.currentTarget.host = $host())}>F4 {show($host())}</p>
