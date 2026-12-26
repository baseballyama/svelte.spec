<script module>
	let m0 = 0;
</script>

<script>
	import Child from './Child1.svelte';
	import { s } from './stores.js';
	let a0 = 3;
	let b0 = 2;
	let o0 = { 0: 4, 1: 0 };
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
	$: console.log(2, m0);
	$: console.log(1, o0[0]);
</script>

<p>{t()}</p>
<i>{a0}</i>
<i>{b0}</i>
<i>{$s}</i>
<i>{o0[0]}</i>
<i>{o0[1]}</i>
<button id="e0" on:click={() => {
	a0 = 9;
	$s = 5;
}}>0</button>
<button id="e5" on:click={() => {
	b0++;
}}>5</button>
<Child bind:p1={a0} bind:q1={b0} />
