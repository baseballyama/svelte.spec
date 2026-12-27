<script>
	import { show } from './host.js';

	let { ...rest } = $props();
	console.log('F8#0 script ' + show($host()));
	console.log('F8#1 script ' + show($host()));
</script>

<p onclick={(e) => (e.currentTarget.host = $host())}>F8 {show($host())}</p>
