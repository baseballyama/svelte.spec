<script module>
	let m0 = 1;
</script>

<script>
	import Child from './Child1.svelte';
	import { s } from './stores.js';
	let a0 = 1;
	let b0 = 2;
	let o0 = { 0: 2, 1: 4 };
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
	$: console.log(1, g0());
	$: y0 = o0[0];
	b0 = 1;
	$: console.log(2, $s + 4);
</script>

<p>{t()}</p>
<i>{a0}</i>
<i>{b0}</i>
<i>{y0}</i>
<i>{$s}</i>
<i>{o0[0]}</i>
<i>{o0[1]}</i>
<button id="e0" on:click={() => {
	m0 += 2;
	a0 += 3;
}}>0</button>
<button id="e3" on:click={() => {
	a0++;
}}>3</button>
<button id="e4" on:click={() => {
	b0++;
}}>4</button>
<button id="e5" on:click={() => {
	a0++;
}}>5</button>
<Child p1={y0} r1={b0} />
