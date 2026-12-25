<script>
	import { say, custom, logged, objects } from './stores.js';
	const a = logged(0, 1);
	const b = custom(1, { init: 5, returns: 'object' });
	a.set(2);
	say(() => $a);
	$a = 3;
	say(() => $a);
	say(() => $b);
	$b = 6;
	say(() => $b);
</script>

<button onclick={() => { a.set(4); say(() => $a); $a = 5; say(() => $a); $b = 7; say(() => $b) }}></button>


