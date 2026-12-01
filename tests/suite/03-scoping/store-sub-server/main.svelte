<script>
	import { logged } from './store.js';
	const s = logged('v', 's');
	console.log('script', $s);
	$s = 'w';
</script>

<p>{$s}{$s}</p>
