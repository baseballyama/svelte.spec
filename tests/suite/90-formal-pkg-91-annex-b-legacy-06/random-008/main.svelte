<script>
	import Child from './Child1.svelte';
	import { s } from './stores.js';
	let a0 = 0;
	let b0 = 0;
	let o0 = { 0: 3, 1: 1 };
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
	b0 = 3;
	$: {
		b0 = $s;
		for (let i = 0; i < 2; i++) {
			console.log(2, y0 + y0);
			if (3 < o0[1]) {
				break;
			}
		}
		console.log(3, y0 + o0[0]);
	}
	$: y0 = y0;
	$: console.log(1, b0);
</script>

<p>{t()}</p>
<i>{a0}</i>
<i>{b0}</i>
<i>{y0}</i>
<i>{$s}</i>
<i>{o0[0]}</i>
<i>{o0[1]}</i>
<button id="e0" on:click={() => {
	y0 += 1;
	a0 = 5;
}}>0</button>
<button id="e4" on:click={() => {
	b0++;
}}>4</button>
<Child p1={b0} bind:q1={a0} />
