<script>
	import { show } from './host.js';

	let { ...rest } = $props();
	$effect(() => {
		console.log('F10#0 effect ' + show($host()));
		return () => console.log('F10#0 teardown ' + show($host()));
	});
	$effect(() => {
		console.log('F10#1 effect ' + show($host()));
		return () => console.log('F10#1 teardown ' + show($host()));
	});
	$effect(() => {
		console.log('F10#2 effect ' + show($host()));
		return () => console.log('F10#2 teardown ' + show($host()));
	});
	$effect.pre(() => console.log('F10#3 script ' + show($host())));
</script>

<p onclick={(e) => (e.currentTarget.host = $host())}>F10 {show($host())}</p>
