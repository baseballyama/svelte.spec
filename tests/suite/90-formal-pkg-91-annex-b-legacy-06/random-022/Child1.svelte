<script module>
	let m1 = 2;
</script>

<script>
	import { s } from './stores.js';
	export let p1;
	let a1 = 2;
	let b1 = 1;
	let o1 = { 0: 1, 1: 4 };
	function g1() {
		return a1 + 1;
	}
	function f1() {
		b1 = b1 + 1;
	}
	const t = () => {
		console.log('T', 1);
		return '';
	};
	$: {
		$s = b1;
		$s = 0 + p1;
		console.log(13, $$props.p1);
	}
	$: {
		console.log(8, 2 + 3);
		console.log(9, 2);
		console.log(10, p1);
	}
	$: console.log(14, 1);
	$: {
		console.log(11, 4);
		f1();
		console.log(12, 1);
	}
	$: y1 = g1() + 3;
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
	$s = 4;
}}>1</button>
<button id="e3" on:click={() => {
	b1++;
}}>3</button>
