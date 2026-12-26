<script module>
	let m2 = 0;
</script>

<script>
	import { s } from './stores.js';
	export let p2;
	export let q2;
	let a2 = 1;
	let b2 = 3;
	let o2 = { 0: 1, 1: 2 };
	function g2() {
		return a2 + 1;
	}
	function f2() {
		b2 = b2 + 1;
	}
	const t = () => {
		console.log('T', 2);
		return '';
	};
	$: console.log(16, a2);
	$: {
		p2 = a2;
		{
			const v = g2();
			console.log(17, v);
			q2 = v;
		}
		console.log(18, p2);
	}
	$: y2 = o2[1] + 2;
	b2 = 5;
	$: {
		q2 = p2 + 1;
		{
			const v = 0;
			console.log(14, v);
			m2 = v;
		}
		console.log(15, g2() + 1);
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
	$s = 8;
	y2 = 9;
}}>2</button>
