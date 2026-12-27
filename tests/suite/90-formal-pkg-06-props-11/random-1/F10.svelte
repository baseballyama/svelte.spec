<script>
	import { show } from './host.js';

	let { ...rest } = $props();
	console.log('F10#0 script ' + show($host()));
	$effect.pre(() => console.log('F10#1 script ' + show($host())));
</script>

<p onclick={(e) => (e.currentTarget.host = $host())}>F10 {show($host())}</p>
