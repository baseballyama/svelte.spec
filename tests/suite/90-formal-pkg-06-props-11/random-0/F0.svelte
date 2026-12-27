<script>
	import { show } from './host.js';

	let { ...rest } = $props();
	$effect.pre(() => console.log('F0#0 script ' + show($host())));
	$effect.pre(() => console.log('F0#1 script ' + show($host())));
	$effect.pre(() => console.log('F0#2 script ' + show($host())));
</script>

<p onclick={(e) => (e.currentTarget.host = $host())}>F0 {show($host())}</p>
