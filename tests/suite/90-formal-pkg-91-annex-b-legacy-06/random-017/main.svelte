<script module>
	let m0 = 0;
</script>

<script>
	import Child from './Child1.svelte';
	let a0 = 3;
	let b0 = 3;
	let o0 = { 0: 4, 1: 2 };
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
		m0 = b0;
		console.log(5, o0[0] + b0);
		console.log(6, a0);
	}
	$: {
		console.log(3, m0);
		o0[0] = g0();
		console.log(4, o0[0]);
	}
	$: {
		console.log(1, b0 + 1);
		const h0 = () => {
			m0 = a0 + a0;
		};
		console.log(2, b0 + a0);
	}
</script>

<p>{t()}</p>
<i>{a0}</i>
<i>{b0}</i>
<i>{o0[0]}</i>
<i>{o0[1]}</i>
<button id="e0" on:click={() => {
	b0 += 2;
	m0 += 1;
}}>0</button>
<Child p1={a0} />
