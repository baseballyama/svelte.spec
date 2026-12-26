<script module>
	let m0 = 0;
</script>

<script>
	import Child from './Child1.svelte';
	let a0 = 3;
	let b0 = 1;
	let o0 = { 0: 2, 1: 5 };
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
	$: y0 = m0;
	$: {
		console.log(4, b0 + 2);
		m0 = b0;
		console.log(5, m0 + 2);
	}
	$: console.log(6, a0);
	a0 = 2;
	$: {
		console.log(1, g0());
		console.log(2, a0 + 2);
		console.log(3, y0);
	}
</script>

<p>{t()}</p>
<i>{a0}</i>
<i>{b0}</i>
<i>{y0}</i>
<i>{o0[0]}</i>
<i>{o0[1]}</i>
<button id="e0" on:click={() => {
	a0 += 3;
	b0 += 2;
}}>0</button>
<button id="e3" on:click={() => {
	a0++;
}}>3</button>
<Child p1={y0} r1={a0} />
