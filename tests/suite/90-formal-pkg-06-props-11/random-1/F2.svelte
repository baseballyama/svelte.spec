<script>
	import { show } from './host.js';

	let { ...rest } = $props();
	$effect(() => {
		console.log('F2#0 effect ' + show($host()));
	});
	console.log('F2#1 script ' + show($host()));
</script>

<p onclick={(e) => (e.currentTarget.host = $host())}>F2 {show($host())}</p>
