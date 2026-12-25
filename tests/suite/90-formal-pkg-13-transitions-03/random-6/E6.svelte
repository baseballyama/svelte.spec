<script>
	import { event } from './trace.js';

	let { id, g } = $props();
</script>

<p {id} transition:g.v4|global={g.v6 + g.d0} onintrostart={event} onintroend={event} onoutrostart={event} onoutroend={event}>own</p>
