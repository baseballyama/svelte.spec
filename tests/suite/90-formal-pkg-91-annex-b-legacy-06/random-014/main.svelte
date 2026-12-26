<script module>
	let m0 = 2;
</script>

<script>
	import Child from './Child1.svelte';
	import { s } from './stores.js';
	let a0 = 2;
	let b0 = 2;
	let o0 = { 0: 1, 1: 4 };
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
		o0[1] = o0[0];
		console.log(1, b0);
		console.log(2, m0);
	}
	$: y0 = m0 + 2;
	$: {
		console.log(3, y0);
		const h0 = () => {
			y0++;
		};
		console.log(4, $s);
	}
	$: console.log(5, b0);
</script>

<p>{t()}</p>
<i>{a0}</i>
<i>{b0}</i>
<i>{y0}</i>
<i>{$s}</i>
<i>{o0[0]}</i>
<i>{o0[1]}</i>
<button id="e0" on:click={() => {
	m0 += 1;
}}>0</button>
<button id="e2" on:click={() => {
	b0++;
}}>2</button>
<button id="e3" on:click={() => {
	b0++;
}}>3</button>
<button id="e4" on:click={() => {
	a0++;
}}>4</button>
<Child p1={y0} r1={2} />
