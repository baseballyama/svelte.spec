<script>
	import Child from './Child1.svelte';
	import { s } from './stores.js';
	let a0 = 0;
	let b0 = 3;
	let o0 = { 0: 1, 1: 1 };
	function g0() {
		return a0 + 1;
	}
	function f0() {
		b0 = 3;
	}
	const t = () => {
		console.log('T', 0);
		return '';
	};
	$: {
		$s = b0;
		$s += 3;
		console.log(1, 2 + $s);
	}
	$: console.log(3, y0 + $s);
	$: ({ y0, b0 } = { y0: 2, b0: 4 + b0 });
	$: console.log(4, $s);
	$: {
		o0[0] = g0();
		const h0 = () => {
			$s = y0;
		};
		console.log(2, $s);
	}
	b0 = 4;
</script>

<p>{t()}</p>
<i>{a0}</i>
<i>{b0}</i>
<i>{y0}</i>
<i>{$s}</i>
<i>{o0[0]}</i>
<i>{o0[1]}</i>
<button id="e0" on:click={() => {
	$s += 3;
	a0 = 0;
}}>0</button>
<button id="e4" on:click={() => {
	a0++;
}}>4</button>
<Child p1={y0} />
