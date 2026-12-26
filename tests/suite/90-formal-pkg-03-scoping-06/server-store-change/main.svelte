<script>
	import { say, stores } from './data.js';
	let a = $state.raw(stores[0]);
	const b = 5;
	const c = stores[2];
	say(() => $a);
	a = stores[1];
</script>

{say(() => $a)}{say(() => ($a = 3))}{say(() => $a)}{say(() => $b)}{say(() => $c)}
