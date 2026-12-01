<script>
	import { quiet } from './store.js';
	const s = quiet('1', 's');
	const t = quiet('5', 't');
	const b = quiet(1n, 'b');
	const post = $s++;
	const pre = --$t;
	const big = $b++;
	console.log(typeof post, post, typeof pre, pre, typeof big, big);
</script>

<p>{$s} {$t} {$b}</p>
