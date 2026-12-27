<script>
	import { show } from './host.js';

	let { ...rest } = $props();
	$effect.pre(() => console.log('F0#0 script ' + show($host())));
	$effect(() => {
		console.log('F0#1 effect ' + show($host()));
		return () => console.log('F0#1 teardown ' + show($host()));
	});
	$effect(() => {
		console.log('F0#2 effect ' + show($host()));
	});
	console.log('F0#3 script ' + show($host()));
</script>

<p onclick={(e) => (e.currentTarget.host = $host())}>F0 {show($host())}</p>
