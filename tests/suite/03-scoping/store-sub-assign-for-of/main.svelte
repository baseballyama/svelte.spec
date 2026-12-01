<script>
	import { quiet } from './store.js';
	const s = quiet(0, 's');
	const t = quiet('', 't');
	for ($s of [7, 8]);
	for ($t in { k: 1 });
</script>

<p>{$s} {$t}</p>
