<script>
	import { event } from './trace.js';

	let { id, g } = $props();
	const l1 = $derived(g.d1 + g.v2);
</script>

<p {id} out:g.v1={l1 + g.v2} onintrostart={event} onintroend={event} onoutrostart={event} onoutroend={event}>own</p>
