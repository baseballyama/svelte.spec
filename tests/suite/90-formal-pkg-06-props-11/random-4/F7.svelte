<script>
	import { show } from './host.js';

	let { ...rest } = $props();
	$effect(() => {
		console.log('F7#0 effect ' + show($host()));
		return () => console.log('F7#0 teardown ' + show($host()));
	});
	$effect(() => {
		console.log('F7#1 effect ' + show($host()));
		return () => console.log('F7#1 teardown ' + show($host()));
	});
</script>

<p onclick={(e) => (e.currentTarget.host = $host())}>F7 {show($host())}</p>
