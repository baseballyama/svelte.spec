<script module>
	let m1 = 1;
</script>

<script>
	import Child from './Child2.svelte';
	import { s } from './stores.js';
	export let p1;
	let a1 = 0;
	let b1 = 2;
	let o1 = { 0: 4, 1: 5 };
	function g1() {
		return a1 + 1;
	}
	function f1() {
		a1 = 2;
	}
	const t = () => {
		console.log('T', 1);
		return '';
	};
	$: {
		console.log(8, 1);
		for (let i = 0; i < 2; i++) {
			m1 = g1();
			if (3 < 4) {
				break;
			}
		}
		console.log(9, g1());
	}
	$: {
		console.log(11, $s);
		for (let i = 0; i < 2; i++) {
			f1();
			if (3 < m1) {
				break;
			}
		}
		console.log(12, g1());
	}
	$: console.log(10, a1 + 1);
	$: y1 = p1;
	$: {
		a1 = $$props.p1 + m1;
		{
			const v = $$props.r1;
			console.log(6, v);
			$s = v;
		}
		console.log(7, 4 + $s);
	}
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
	p1 += 3;
}}>1</button>
<Child p2={p1} q2={9} />
