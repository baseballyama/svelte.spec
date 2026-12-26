<script module>
	let m0 = 3;
</script>

<script>
	import Child from './Child1.svelte';
	let a0 = 2;
	let b0 = 1;
	let o0 = { 0: 4, 1: 4 };
	function g0() {
		return a0 + 1;
	}
	function f0() {
		b0 = 7;
	}
	const t = () => {
		console.log('T', 0);
		return '';
	};
	console.log(4, a0);
	$: {
		f0();
		const h0 = () => {
			console.log(2, b0 + 4);
		};
		console.log(3, o0[0]);
	}
	$: console.log(1, m0);
</script>

<p>{t()}</p>
<i>{a0}</i>
<i>{b0}</i>
<i>{o0[0]}</i>
<i>{o0[1]}</i>
<button id="e0" on:click={() => {
	m0 += 3;
	m0 += 1;
}}>0</button>
<button id="e3" on:click={() => {
	a0++;
}}>3</button>
<button id="e4" on:click={() => {
	a0++;
}}>4</button>
<Child p1={a0} bind:q1={b0} />
