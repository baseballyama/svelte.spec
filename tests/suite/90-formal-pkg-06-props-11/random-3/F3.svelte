<script>
	import { show } from './host.js';

	let { ...rest } = $props();
	$effect.pre(() => console.log('F3#0 script ' + show($host())));
	$effect.pre(() => console.log('F3#1 script ' + show($host())));
</script>

<p onclick={(e) => (e.currentTarget.host = $host())}>F3 {show($host())}</p>
