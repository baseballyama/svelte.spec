<script module>
	let m0 = 4;
</script>

<script>
	import Child from './Child1.svelte';
	let a0 = 1;
	let b0 = 2;
	let o0 = { 0: 1, 1: 3 };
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
	$: y0 = o0[0];
	$: {
		a0 += 2;
		{
			const v = a0;
			console.log(1, v);
			a0 = v;
		}
		console.log(2, 4 + m0);
	}
	$: {
		y0 = o0[1];
		y0++;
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
	b0 += 1;
	b0 += 1;
}}>0</button>
<button id="e2" on:click={() => {
	b0++;
}}>2</button>
<button id="e4" on:click={() => {
	b0++;
}}>4</button>
<Child p1={b0} bind:q1={a0} r1={y0} />
