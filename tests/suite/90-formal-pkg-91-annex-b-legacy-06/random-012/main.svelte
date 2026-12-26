<script module>
	let m0 = 2;
</script>

<script>
	import Child from './Child1.svelte';
	let a0 = 3;
	let b0 = 3;
	let o0 = { 0: 0, 1: 3 };
	function g0() {
		return a0 + 1;
	}
	function f0() {
		b0 = b0 + 1;
	}
	const t = () => {
		console.log('T', 0);
		return '';
	};
	$: console.log(1, 2);
	$: ({ y0, b0 } = { y0: m0 + 3, b0: 4 + 2 });
	$: console.log(2, o0[0]);
	console.log(3, a0);
	a0 = 3;
</script>

<p>{t()}</p>
<i>{a0}</i>
<i>{b0}</i>
<i>{y0}</i>
<i>{o0[0]}</i>
<i>{o0[1]}</i>
<button id="e0" on:click={() => {
	b0 += 2;
}}>0</button>
<button id="e4" on:click={() => {
	a0++;
}}>4</button>
<Child bind:p1={b0} />
