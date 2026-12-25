<script>
	import { call } from './stores.js';
	let { state = call('state'), other: derived = call('derived'), n: effect = call('effect') } = $props();
</script>

<p>{$state('x')}</p>
<p>{$derived('x')}</p>
<p>{$effect('x')}</p>
