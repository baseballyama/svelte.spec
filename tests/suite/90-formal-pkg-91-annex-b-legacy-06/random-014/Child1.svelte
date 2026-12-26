<script>
	import { s } from './stores.js';
	export let p1;
	let a1 = 2;
	let b1 = 2;
	let o1 = { 0: 4, 1: 5 };
	function g1() {
		return a1 + 1;
	}
	function f1() {
		a1 = 4;
	}
	const t = () => {
		console.log('T', 1);
		return '';
	};
	$: {
		o1[0] = p1 + $$props.r1;
		(() => {
			console.log(7, b1);
			console.log(8, $$props.p1 + 3);
		})();
		console.log(9, b1);
	}
	b1 = 4;
	console.log(10, $s);
	$: console.log(6, b1);
</script>

<p>{t()}</p>
<i>{a1}</i>
<i>{b1}</i>
<i>{p1}</i>
<i>{$s}</i>
<i>{o1[0]}</i>
<i>{o1[1]}</i>
<button id="e1" on:click={() => {
	p1 = 2;
}}>1</button>
