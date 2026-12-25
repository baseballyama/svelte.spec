<script module>
	import { text } from './stores.js';
	const both = text('module');
</script>

<script>
	var again = text('first');
	var again = text('last');
	const both = text('instance');
</script>

<p>{$again}</p>
<p>{$both}</p>
