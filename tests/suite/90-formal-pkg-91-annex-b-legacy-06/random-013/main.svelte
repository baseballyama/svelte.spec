<script>
	import { s } from './stores.js';
	let a0 = 3;
	let b0 = 2;
	let o0 = { 0: 2, 1: 4 };
	function g0() {
		return a0 + 1;
	}
	function f0() {
		b0 = 5;
	}
	const t = () => {
		console.log('T', 0);
		return '';
	};
	$: y0 = o0[1];
	$: console.log(3, o0[1]);
	$: {
		console.log(1, b0 + a0);
		y0 += 2;
		console.log(2, o0[0]);
	}
</script>

<p>{t()}</p>
<i>{a0}</i>
<i>{b0}</i>
<i>{y0}</i>
<i>{$s}</i>
<i>{o0[0]}</i>
<i>{o0[1]}</i>
<button id="e0" on:click={() => {
	$s = 2;
	y0 += 1;
}}>0</button>
<button id="e1" on:click={() => {
	a0++;
}}>1</button>
<button id="e2" on:click={() => {
	b0++;
}}>2</button>
<button id="e3" on:click={() => {
	b0++;
}}>3</button>
