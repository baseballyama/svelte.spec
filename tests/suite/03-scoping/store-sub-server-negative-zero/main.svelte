<script>
	import { logged } from './store.js';
	const s = logged(0, 's');
	console.log(1 / $s);
	$s = -0;
	console.log(1 / $s);
</script>

<p>{1 / $s}</p>
