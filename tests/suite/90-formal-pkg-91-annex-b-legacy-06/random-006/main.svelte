<script>
	import Child from './Child1.svelte';
	let a0 = 2;
	let b0 = 1;
	let o0 = { 0: 5, 1: 4 };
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
		a0 += 2;
		b0 = b0;
		console.log(1, o0[0]);
	}
	$: console.log(2, a0);
	a0 = 3;
	$: {
		a0 = b0;
		(() => {
			console.log(3, a0);
			console.log(4, b0 + g0());
		})();
		console.log(5, o0[0]);
	}
	console.log(6, g0());
</script>

<p>{t()}</p>
<i>{a0}</i>
<i>{b0}</i>
<i>{o0[0]}</i>
<i>{o0[1]}</i>
<button id="e0" on:click={() => {
	b0 += 2;
}}>0</button>
<button id="e2" on:click={() => {
	b0++;
}}>2</button>
<button id="e4" on:click={() => {
	a0++;
}}>4</button>
<Child q1={b0} r1={a0} />
