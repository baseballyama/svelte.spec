<script>
	import { event } from './trace.js';

	let { id, g } = $props();
</script>

<p {id} in:g.v3 out:g.v4|global={g.d0} onintrostart={event} onintroend={event} onoutrostart={event} onoutroend={event}>own</p>
