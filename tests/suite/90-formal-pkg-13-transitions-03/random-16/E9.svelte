<script>
	import { event } from './trace.js';

	let { id, g } = $props();
</script>

<p {id} in:g.v3 out:g.v3={g.v5} onintrostart={event} onintroend={event} onoutrostart={event} onoutroend={event}>own</p>
