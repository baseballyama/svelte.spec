<script>
	import { event } from './trace.js';

	let { id, g } = $props();
</script>

<p {id} out:g.v4 onintrostart={event} onintroend={event} onoutrostart={event} onoutroend={event}>own</p>
