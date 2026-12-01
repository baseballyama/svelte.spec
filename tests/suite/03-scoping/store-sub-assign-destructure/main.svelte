<script>
	import { quiet } from './store.js';
	const a = quiet(0, 'a');
	const b = quiet(0, 'b');
	const c = quiet(null, 'c');
	const r = ([$a, $b] = [1, 2]);
	console.log('result', JSON.stringify(r));
	({ x: $a, ...$c } = { x: 5, y: 6 });
	[$a = 9] = [];
</script>

<p>{$a} {$b} {JSON.stringify($c)}</p>
