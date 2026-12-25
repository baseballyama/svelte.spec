<script>
	import { event } from './trace.js';

	let { id, g } = $props();
</script>

<p {id} in:g.v4|global={g.v5} onintrostart={event} onintroend={event} onoutrostart={event} onoutroend={event}>own</p>
