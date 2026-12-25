<script>
	let x = 0, y;
	import { state } from './stores.js';
	let d = $derived($state);
	$: y = x;
</script>

<p>text</p>
