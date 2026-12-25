<script>
	import { event } from './trace.js';

	let { id, g } = $props();
</script>

<p {id} in:g.v4={g.d0} out:g.v3={g.d0} onintrostart={event} onintroend={event} onoutrostart={event} onoutroend={event}>own</p>
