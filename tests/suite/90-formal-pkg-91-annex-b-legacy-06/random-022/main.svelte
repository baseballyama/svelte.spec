<script>
	import Child from './Child1.svelte';
	import { s } from './stores.js';
	let a0 = 2;
	let b0 = 1;
	let o0 = { 0: 0, 1: 5 };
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
	b0 = 2;
	$: ({ y0, b0 } = { y0: b0, b0: g0() + 1 });
	$: console.log(6, b0);
	$: {
		console.log(1, $s);
		console.log(2, $s + o0[0]);
		console.log(3, o0[0] + 3);
	}
	console.log(7, g0());
	$: {
		$s = o0[1] + 1;
		(() => {
			o0[0] = o0[1] + 3;
			console.log(4, $s);
		})();
		console.log(5, b0);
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
	a0 = 5;
	$s += 3;
}}>0</button>
<button id="e2" on:click={() => {
	a0++;
}}>2</button>
<button id="e4" on:click={() => {
	b0++;
}}>4</button>
<Child p1={y0} />
