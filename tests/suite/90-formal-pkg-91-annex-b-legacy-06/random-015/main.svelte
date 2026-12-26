<script>
	let a0 = 1;
	let b0 = 2;
	let o0 = { 0: 2, 1: 2 };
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
		console.log(3, b0);
		for (let i = 0; i < 2; i++) {
			b0 += 2;
			if (3 < 2) {
				break;
			}
		}
		console.log(4, b0);
	}
	$: ({ y0, b0 } = { y0: b0, b0: a0 + o0[0] });
	$: console.log(1, g0());
	console.log(5, o0[1]);
	$: console.log(2, o0[1]);
</script>

<p>{t()}</p>
<i>{a0}</i>
<i>{b0}</i>
<i>{y0}</i>
<i>{o0[0]}</i>
<i>{o0[1]}</i>
<button id="e0" on:click={() => {
	o0[1] = 1;
	y0 = 9;
}}>0</button>
<button id="e1" on:click={() => {
	b0++;
}}>1</button>
<button id="e2" on:click={() => {
	a0++;
}}>2</button>
<button id="e3" on:click={() => {
	b0++;
}}>3</button>
