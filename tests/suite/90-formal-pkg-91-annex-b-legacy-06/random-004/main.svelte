<script>
	import { s } from './stores.js';
	let a0 = 3;
	let b0 = 1;
	let o0 = { 0: 5, 1: 2 };
	function g0() {
		return a0 + 1;
	}
	function f0() {
		b0 = 8;
	}
	const t = () => {
		console.log('T', 0);
		return '';
	};
	$: console.log(4, a0);
	$: console.log(5, o0[0] + 3);
	a0 = 1;
	$: {
		console.log(1, b0);
		{
			const v = o0[0] + 1;
			console.log(2, v);
			$s = v;
		}
		console.log(3, g0());
	}
	$: ({ y0, b0 } = { y0: o0[1] + g0(), b0: y0 + b0 });
</script>

<p>{t()}</p>
<i>{a0}</i>
<i>{b0}</i>
<i>{y0}</i>
<i>{$s}</i>
<i>{o0[0]}</i>
<i>{o0[1]}</i>
<button id="e0" on:click={() => {
	y0 += 3;
	b0 = 1;
}}>0</button>
<button id="e1" on:click={() => {
	b0++;
}}>1</button>
<button id="e2" on:click={() => {
	a0++;
}}>2</button>
<button id="e3" on:click={() => {
	a0++;
}}>3</button>
