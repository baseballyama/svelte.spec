<script>
	import { s } from './stores.js';
	export let p2;
	export let q2;
	let a2 = 3;
	let b2 = 3;
	let o2 = { 0: 5, 1: 0 };
	function g2() {
		return a2 + 1;
	}
	function f2() {
		a2 = 9;
	}
	const t = () => {
		console.log('T', 2);
		return '';
	};
	$: console.log(6, q2);
	$: ({ y2, b2 } = { y2: a2, b2: q2 });
	$: console.log(7, 3);
</script>

<p>{t()}</p>
<i>{a2}</i>
<i>{b2}</i>
<i>{p2}</i>
<i>{q2}</i>
<i>{y2}</i>
<i>{$s}</i>
<i>{o2[0]}</i>
<i>{o2[1]}</i>
<button id="e2" on:click={() => {
	y2 += 1;
	a2 = 5;
}}>2</button>
<button id="e4" on:click={() => {
	b2++;
}}>4</button>
