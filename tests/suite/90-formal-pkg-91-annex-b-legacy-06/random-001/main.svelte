<script>
	import { s } from './stores.js';
	let a0 = 1;
	let b0 = 0;
	let o0 = { 0: 0, 1: 3 };
	function g0() {
		return a0 + 1;
	}
	function f0() {
		a0 = 6;
	}
	const t = () => {
		console.log('T', 0);
		return '';
	};
	$: ({ y0, b0 } = { y0: a0, b0: a0 + $s });
	$: {
		console.log(1, $s);
		{
			const v = g0();
			console.log(2, v);
			y0 = v;
		}
		console.log(3, 1);
	}
	a0 = 4;
	$: {
		console.log(4, a0);
		(() => {
			console.log(5, a0);
			console.log(6, o0[1]);
		})();
		console.log(7, y0);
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
	a0 = 6;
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
