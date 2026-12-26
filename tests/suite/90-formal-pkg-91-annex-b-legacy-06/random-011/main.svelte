<script module>
	let m0 = 4;
</script>

<script>
	import { s } from './stores.js';
	let a0 = 0;
	let b0 = 0;
	let o0 = { 0: 2, 1: 0 };
	function g0() {
		return a0 + 1;
	}
	function f0() {
		a0 = 8;
	}
	const t = () => {
		console.log('T', 0);
		return '';
	};
	$: {
		y0 += 3;
		console.log(2, g0() + b0);
		console.log(3, g0() + m0);
	}
	$: ({ y0, b0 } = { y0: g0() + y0, b0: m0 + b0 });
	b0 = 3;
	$: console.log(1, g0());
</script>

<p>{t()}</p>
<i>{a0}</i>
<i>{b0}</i>
<i>{y0}</i>
<i>{$s}</i>
<i>{o0[0]}</i>
<i>{o0[1]}</i>
<button id="e0" on:click={() => {
	$s = 4;
}}>0</button>
<button id="e1" on:click={() => {
	b0++;
}}>1</button>
<button id="e2" on:click={() => {
	b0++;
}}>2</button>
<button id="e3" on:click={() => {
	b0++;
}}>3</button>
