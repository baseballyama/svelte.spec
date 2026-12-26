<script>
	import Child from './Child1.svelte';
	import { s } from './stores.js';
	let a0 = 0;
	let b0 = 2;
	let o0 = { 0: 1, 1: 1 };
	function g0() {
		return a0 + 1;
	}
	function f0() {
		a0 = 7;
	}
	const t = () => {
		console.log('T', 0);
		return '';
	};
	$: console.log(5, $s + 2);
	$: console.log(4, b0);
	$: {
		f0();
		(() => {
			f0();
			console.log(1, a0);
		})();
		console.log(2, b0 + 2);
	}
	$: {
		a0 += 3;
		for (let i = 0; i < 2; i++) {
			f0();
			if (3 < o0[0]) {
				break;
			}
		}
		console.log(3, o0[1] + o0[1]);
	}
</script>

<p>{t()}</p>
<i>{a0}</i>
<i>{b0}</i>
<i>{$s}</i>
<i>{o0[0]}</i>
<i>{o0[1]}</i>
<button id="e0" on:click={() => {
	b0 = 8;
}}>0</button>
<button id="e3" on:click={() => {
	b0++;
}}>3</button>
<button id="e5" on:click={() => {
	a0++;
}}>5</button>
<Child bind:p1={a0} />
