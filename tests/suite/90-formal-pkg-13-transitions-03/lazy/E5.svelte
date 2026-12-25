<script>
	import { event } from './trace.js';

	let { id, g } = $props();
</script>

<p {id} transition:g.v1={g.v2} onintrostart={event} onintroend={event} onoutrostart={event} onoutroend={event}>own</p>
