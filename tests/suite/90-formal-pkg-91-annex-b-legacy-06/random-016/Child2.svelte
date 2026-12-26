<script>
	import { s } from './stores.js';
	let a2 = 3;
	let b2 = 2;
	let o2 = { 0: 2, 1: 5 };
	function g2() {
		return a2 + 1;
	}
	function f2() {
		a2 = 4;
	}
	const t = () => {
		console.log('T', 2);
		return '';
	};
	$: {
		a2 = o2[1] + o2[0];
		const h0 = () => {
			a2++;
		};
		console.log(19, $$props.r2 + 2);
	}
	$: console.log(17, $$props.p2 + o2[1]);
	$: console.log(18, b2);
	a2 = 1;
	console.log(20, b2 + o2[1]);
</script>

<p>{t()}</p>
<i>{a2}</i>
<i>{b2}</i>
<i>{$s}</i>
<i>{o2[0]}</i>
<i>{o2[1]}</i>
<button id="e2" on:click={() => {
	a2 += 1;
}}>2</button>
<button id="e3" on:click={() => {
	a2++;
}}>3</button>
<button id="e5" on:click={() => {
	b2++;
}}>5</button>
