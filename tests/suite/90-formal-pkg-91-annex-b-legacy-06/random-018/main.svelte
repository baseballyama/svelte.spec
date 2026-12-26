<script>
	import { s } from './stores.js';
	let a0 = 3;
	let b0 = 2;
	let o0 = { 0: 0, 1: 0 };
	function g0() {
		return a0 + 1;
	}
	function f0() {
		a0 = b0 + 1;
	}
	const t = () => {
		console.log('T', 0);
		return '';
	};
	$: y0 = o0[0] + 3;
	$: console.log(7, $s + y0);
	console.log(11, b0);
	$: {
		console.log(8, $s);
		{
			const v = y0 + 2;
			console.log(9, v);
			y0 = v;
		}
		console.log(10, g0() + y0);
	}
	$: {
		console.log(4, o0[1]);
		{
			const v = o0[1] + 3;
			console.log(5, v);
			b0 = v;
		}
		console.log(6, o0[0]);
	}
	$: {
		console.log(1, b0);
		if (b0 < 4) {
			console.log(2, o0[0]);
		} else {
			o0[0] += 2;
		}
		console.log(3, g0() + 3);
	}
	a0 = 1;
</script>

<p>{t()}</p>
<i>{a0}</i>
<i>{b0}</i>
<i>{y0}</i>
<i>{$s}</i>
<i>{o0[0]}</i>
<i>{o0[1]}</i>
<button id="e0" on:click={() => {
	y0 = 8;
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
