<script module>
	let m1 = 0;
</script>

<script>
	import Child from './Child2.svelte';
	import { s } from './stores.js';
	export let p1;
	export let q1;
	let a1 = 3;
	let b1 = 3;
	let o1 = { 0: 3, 1: 1 };
	function g1() {
		return a1 + 1;
	}
	function f1() {
		a1 = 5;
	}
	const t = () => {
		console.log('T', 1);
		return '';
	};
	$: console.log(16, $s + 1);
	$: {
		console.log(13, q1);
		console.log(14, p1 + 2);
		console.log(15, g1() + 4);
	}
	b1 = 5;
	$: {
		m1++;
		if ($$props.r1 < 5) {
			y1 += 3;
		} else {
			o1[1] = $s + a1;
		}
		console.log(9, g1() + q1);
	}
	$: y1 = $$props.p1;
	$: {
		console.log(10, 3 + $s);
		if ($$props.r1 < 1) {
			o1[1] = a1;
		} else {
			console.log(11, p1 + 1);
		}
		console.log(12, $$props.r1);
	}
</script>

<p>{t()}</p>
<i>{a1}</i>
<i>{b1}</i>
<i>{p1}</i>
<i>{q1}</i>
<i>{y1}</i>
<i>{$s}</i>
<i>{o1[0]}</i>
<i>{o1[1]}</i>
<button id="e1" on:click={() => {
	p1 += 3;
	m1 = 0;
}}>1</button>
<Child  />
