<script>
	import { show } from './host.js';

	let { ...rest } = $props();
	console.log('B#0 script ' + show($host()));
	$effect.pre(() => console.log('B#1 script ' + show($host())));
</script>

<p onclick={(e) => (e.currentTarget.host = $host())}>B {show($host())}</p>
