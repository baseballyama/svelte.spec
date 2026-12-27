<script>
	import { show } from './host.js';

	let { ...rest } = $props();
	$effect.pre(() => console.log('F5#0 script ' + show($host())));
	console.log('F5#1 script ' + show($host()));
</script>

<p onclick={(e) => (e.currentTarget.host = $host())}>F5 {show($host())}</p>
