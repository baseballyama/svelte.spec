<script>
	import { logged } from './store.js';
	const s = logged(2, 's');
	const n = logged(null, 'n');
</script>

<button onclick={() => console.log(($s += 3), ($s **= 2), ($n ??= 'x'))}>go</button>
<p>{$s} {$n}</p>
