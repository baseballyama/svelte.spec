<script module>
	let m1 = 3;
</script>

<script>
	import Child from './Child2.svelte';
	import { s } from './stores.js';
	export let p1;
	let a1 = 0;
	let b1 = 0;
	let o1 = { 0: 4, 1: 5 };
	function g1() {
		return a1 + 1;
	}
	function f1() {
		b1 = 0;
	}
	const t = () => {
		console.log('T', 1);
		return '';
	};
	$: {
		$s = b1;
		const h0 = () => {
			f1();
		};
		console.log(4, p1 + y1);
	}
	$: console.log(3, a1);
	$: ({ y1, b1 } = { y1: $$props.r1 + 2, b1: 2 });
	a1 = 1;
</script>

<p>{t()}</p>
<i>{a1}</i>
<i>{b1}</i>
<i>{p1}</i>
<i>{y1}</i>
<i>{$s}</i>
<i>{o1[0]}</i>
<i>{o1[1]}</i>
<button id="e1" on:click={() => {
	y1 = 6;
	a1 += 2;
}}>1</button>
<Child bind:p2={a1} q2={y1} />
