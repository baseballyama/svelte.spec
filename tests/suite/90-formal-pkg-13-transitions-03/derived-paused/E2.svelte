<script>
	import { event } from './trace.js';

	let { id, g } = $props();
	const l0 = $derived(g.v2 + 1);
</script>

<p {id} in:g.v1={l0} out:g.v1={l0} onintrostart={event} onintroend={event} onoutrostart={event} onoutroend={event}>own</p>
