<script module>
	let m0 = 4;
</script>

<script>
	import Child from './Child1.svelte';
	import { s } from './stores.js';
	let a0 = 0;
	let b0 = 1;
	let o0 = { 0: 5, 1: 0 };
	function g0() {
		return a0 + 1;
	}
	function f0() {
		b0 = 1;
	}
	const t = () => {
		console.log('T', 0);
		return '';
	};
	console.log(8, a0 + o0[1]);
	$: ({ y0, b0 } = { y0: $s + b0, b0: o0[0] });
	$: {
		console.log(5, o0[0]);
		a0++;
		console.log(6, g0() + 2);
	}
	$: console.log(4, g0());
	$: {
		console.log(1, a0);
		{
			const v = y0;
			console.log(2, v);
			a0 = v;
		}
		console.log(3, o0[1]);
	}
	$: console.log(7, 1 + 3);
</script>

<p>{t()}</p>
<i>{a0}</i>
<i>{b0}</i>
<i>{y0}</i>
<i>{$s}</i>
<i>{o0[0]}</i>
<i>{o0[1]}</i>
<button id="e0" on:click={() => {
	y0 += 1;
}}>0</button>
<button id="e4" on:click={() => {
	a0++;
}}>4</button>
<Child bind:p1={a0} q1={y0} r1={b0} />
