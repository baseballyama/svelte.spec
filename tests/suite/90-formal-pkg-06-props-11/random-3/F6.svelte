<script>
	import { show } from './host.js';

	let { ...rest } = $props();
	$effect.pre(() => console.log('F6#0 script ' + show($host())));
	$effect.pre(() => console.log('F6#1 script ' + show($host())));
	console.log('F6#2 script ' + show($host()));
	$effect(() => {
		console.log('F6#3 effect ' + show($host()));
		return () => console.log('F6#3 teardown ' + show($host()));
	});
</script>

<p onclick={(e) => (e.currentTarget.host = $host())}>F6 {show($host())}</p>
