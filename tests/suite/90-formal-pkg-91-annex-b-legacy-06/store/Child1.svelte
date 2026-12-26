<script>
	import { s, r } from './stores.js';
	let b = 0;
	const t = () => {
		console.log('T', 1);
		return '';
	};
	$: console.log(3, $s + $r);
	$: if ($r < 5) {
		console.log(4, 0);
	}
	$: console.log(5, b);
</script>

<p>{t()}</p>
<i>{$s}</i>
<button id="e0" on:click={() => {
	$s = 3;
}}>0</button>
<button id="e1" on:click={() => {
	$s = 3;
}}>1</button>
<button id="e3" on:click={() => {
	$r += 1;
	b++;
}}>3</button>
