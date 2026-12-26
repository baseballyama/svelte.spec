<script module>
	let m1 = 2;
</script>

<script>
	import Child from './Child2.svelte';
	import { s } from './stores.js';
	export let p1;
	export let q1;
	let a1 = 2;
	let b1 = 2;
	let o1 = { 0: 3, 1: 4 };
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
	$: ({ y1, b1 } = { y1: o1[0], b1: o1[1] });
	$: {
		console.log(3, p1);
		m1 = p1 + 1;
		console.log(4, a1);
	}
	$: console.log(5, q1);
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
	p1 = 4;
}}>1</button>
<button id="e3" on:click={() => {
	a1++;
}}>3</button>
<Child bind:p2={y1} q2={p1} r2={b1} />
