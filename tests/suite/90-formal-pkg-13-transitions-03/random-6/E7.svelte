<script>
	import { event } from './trace.js';

	let { id, g } = $props();
</script>

<p {id} transition:g.v3|global={g.v5} onintrostart={event} onintroend={event} onoutrostart={event} onoutroend={event}>own</p>
