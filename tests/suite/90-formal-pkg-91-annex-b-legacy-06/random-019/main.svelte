<script module>
	let m0 = 2;
</script>

<script>
	let a0 = 1;
	let b0 = 1;
	let o0 = { 0: 1, 1: 0 };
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
	$: {
		a0 = o0[1];
		console.log(4, o0[0]);
		console.log(5, g0());
	}
	$: {
		a0 = m0 + m0;
		console.log(6, b0 + 1);
		console.log(7, m0);
	}
	$: console.log(8, m0 + 1);
	$: {
		console.log(1, o0[1]);
		console.log(2, a0);
		console.log(3, b0 + m0);
	}
</script>

<p>{t()}</p>
<i>{a0}</i>
<i>{b0}</i>
<i>{o0[0]}</i>
<i>{o0[1]}</i>
<button id="e0" on:click={() => {
	a0 += 1;
	a0 += 1;
}}>0</button>
<button id="e1" on:click={() => {
	a0++;
}}>1</button>
<button id="e2" on:click={() => {
	b0++;
}}>2</button>
<button id="e3" on:click={() => {
	a0++;
}}>3</button>
