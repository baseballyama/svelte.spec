<script module>
	let m0 = 0;
</script>

<script>
	let a0 = 1;
	let b0 = 0;
	let o0 = { 0: 3, 1: 5 };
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
	$: {
		console.log(2, b0);
		y0 = b0 + 2;
		console.log(3, g0() + a0);
	}
	$: y0 = g0();
	$: {
		y0 = b0;
		if (y0 < 1) {
			m0 = m0 + b0;
			break $;
		} else {
			m0 = o0[1];
		}
		console.log(4, o0[0]);
	}
	$: console.log(1, y0 + 2);
</script>

<p>{t()}</p>
<i>{a0}</i>
<i>{b0}</i>
<i>{y0}</i>
<i>{o0[0]}</i>
<i>{o0[1]}</i>
<button id="e0" on:click={() => {
	a0 = 6;
}}>0</button>
<button id="e1" on:click={() => {
	a0++;
}}>1</button>
<button id="e2" on:click={() => {
	a0++;
}}>2</button>
<button id="e3" on:click={() => {
	b0++;
}}>3</button>
