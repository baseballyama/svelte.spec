<script module>
	let m1 = 4;
</script>

<script>
	import Child from './Child2.svelte';
	import { s } from './stores.js';
	export let p1;
	export let q1;
	let a1 = 1;
	let b1 = 1;
	let o1 = { 0: 1, 1: 5 };
	function g1() {
		return a1 + 1;
	}
	function f1() {
		a1 = b1 + 1;
	}
	const t = () => {
		console.log('T', 1);
		return '';
	};
	$: {
		console.log(8, a1 + $$props.r1);
		o1[1] += 3;
		console.log(9, q1);
	}
	$: {
		m1 = g1();
		for (let i = 0; i < 2; i++) {
			console.log(10, a1 + 1);
			if (3 < q1) {
				break;
			}
		}
		console.log(11, p1);
	}
	$: console.log(12, 0 + b1);
	console.log(13, a1);
	$: {
		console.log(6, p1 + $s);
		for (let i = 0; i < 2; i++) {
			m1 = b1 + p1;
			if (3 < 0) {
				break;
			}
		}
		console.log(7, a1);
	}
</script>

<p>{t()}</p>
<i>{a1}</i>
<i>{b1}</i>
<i>{p1}</i>
<i>{q1}</i>
<i>{$s}</i>
<i>{o1[0]}</i>
<i>{o1[1]}</i>
<button id="e1" on:click={() => {
	$s = 2;
	m1 = 9;
}}>1</button>
<Child bind:p2={q1} q2={4} r2={b1} />
