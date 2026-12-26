<script>
	import Child from './Child1.svelte';
	import { s } from './stores.js';
	let a0 = 3;
	let b0 = 0;
	let o0 = { 0: 3, 1: 2 };
	function g0() {
		return a0 + 1;
	}
	function f0() {
		a0 = 9;
	}
	const t = () => {
		console.log('T', 0);
		return '';
	};
	$: {
		console.log(2, $s + 3);
		console.log(3, y0 + 2);
		console.log(4, a0);
	}
	$: console.log(5, b0 + 3);
	$: y0 = b0;
	$: console.log(1, 3);
	a0 = 5;
</script>

<p>{t()}</p>
<i>{a0}</i>
<i>{b0}</i>
<i>{y0}</i>
<i>{$s}</i>
<i>{o0[0]}</i>
<i>{o0[1]}</i>
<button id="e0" on:click={() => {
	o0[1] = 7;
}}>0</button>
<button id="e3" on:click={() => {
	b0++;
}}>3</button>
<button id="e4" on:click={() => {
	a0++;
}}>4</button>
<button id="e5" on:click={() => {
	b0++;
}}>5</button>
<Child p1={y0} bind:q1={b0} />
