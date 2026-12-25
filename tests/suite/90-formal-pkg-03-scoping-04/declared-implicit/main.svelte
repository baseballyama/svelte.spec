<script>
	import { text } from './stores.js';
	$: count = text('count');
</script>

<p>{$count}</p>
