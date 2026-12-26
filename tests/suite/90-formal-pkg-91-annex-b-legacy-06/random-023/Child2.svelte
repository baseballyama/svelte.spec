<script>
	import { s } from './stores.js';
	export let p2;
	export let q2;
	let a2 = 1;
	let b2 = 3;
	let o2 = { 0: 5, 1: 0 };
	function g2() {
		return a2 + 1;
	}
	function f2() {
		a2 = 5;
	}
	const t = () => {
		console.log('T', 2);
		return '';
	};
	$: {
		y2 = $$props.r2;
		for (let i = 0; i < 2; i++) {
			y2 += 1;
			if (3 < q2) {
				break;
			}
		}
		console.log(6, $s);
	}
	$: ({ y2, b2 } = { y2: o2[0], b2: 4 });
	$: {
		console.log(7, $$props.r2);
		if (y2 < 5) {
			console.log(8, p2);
		} else {
			o2[1] = $$props.p2 + $$props.r2;
		}
		console.log(9, a2);
	}
	$: console.log(5, p2 + 1);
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
	a2 += 2;
}}>2</button>
