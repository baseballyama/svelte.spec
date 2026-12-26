<script>
	import { s } from './stores.js';
	export let p2;
	export let q2;
	let a2 = 3;
	let b2 = 3;
	let o2 = { 0: 1, 1: 5 };
	function g2() {
		return a2 + 1;
	}
	function f2() {
		a2 = b2 + 1;
	}
	const t = () => {
		console.log('T', 2);
		return '';
	};
	$: y2 = g2() + $$props.p2;
	$: {
		f2();
		console.log(14, 4 + 2);
		console.log(15, b2);
	}
	a2 = 5;
	$: console.log(17, g2() + 1);
	$: console.log(16, p2);
	$: {
		a2 = o2[0] + 3;
		f2();
		console.log(13, a2);
	}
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
	q2 += 1;
}}>2</button>
<button id="e4" on:click={() => {
	b2++;
}}>4</button>
