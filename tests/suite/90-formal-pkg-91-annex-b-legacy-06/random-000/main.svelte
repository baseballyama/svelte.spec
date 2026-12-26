<script module>
	let m0 = 1;
</script>

<script>
	import Child from './Child1.svelte';
	import { s } from './stores.js';
	let a0 = 0;
	let b0 = 1;
	let o0 = { 0: 2, 1: 0 };
	function g0() {
		return a0 + 1;
	}
	function f0() {
		a0 = b0 + 1;
	}
	const t = () => {
		console.log('T', 0);
		return '';
	};
	$: y0 = b0;
	$: {
		$s = b0;
		a0 = $s;
		console.log(1, y0);
	}
	$: console.log(3, y0);
	b0 = 5;
	$: console.log(2, g0() + o0[1]);
</script>

<p>{t()}</p>
<i>{a0}</i>
<i>{b0}</i>
<i>{y0}</i>
<i>{$s}</i>
<i>{o0[0]}</i>
<i>{o0[1]}</i>
<button id="e0" on:click={() => {
	a0 += 3;
}}>0</button>
<button id="e2" on:click={() => {
	a0++;
}}>2</button>
<button id="e4" on:click={() => {
	b0++;
}}>4</button>
<Child p1={y0} bind:q1={a0} />
