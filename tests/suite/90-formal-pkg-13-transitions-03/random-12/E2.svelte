<script>
	import { event } from './trace.js';

	let { id, g } = $props();
</script>

<p {id} out:g.v3={g.v6} onintrostart={event} onintroend={event} onoutrostart={event} onoutroend={event}>own</p>
