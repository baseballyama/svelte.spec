<script>
	import { s } from './stores.js';
	export let p1;
	let a1 = 3;
	let b1 = 1;
	let o1 = { 0: 4, 1: 3 };
	function g1() {
		return a1 + 1;
	}
	function f1() {
		b1 = b1 + 1;
	}
	const t = () => {
		console.log('T', 1);
		return '';
	};
	$: console.log(8, $$props.p1 + o1[1]);
	$: {
		o1[1] = g1() + 3;
		const h1 = () => {
			console.log(9, g1());
		};
		console.log(10, g1());
	}
	$: {
		console.log(5, g1());
		{
			const v = $s + 1;
			console.log(6, v);
			o1[0] = v;
		}
		console.log(7, 1 + b1);
	}
	a1 = 3;
</script>

<p>{t()}</p>
<i>{a1}</i>
<i>{b1}</i>
<i>{p1}</i>
<i>{$s}</i>
<i>{o1[0]}</i>
<i>{o1[1]}</i>
<button id="e1" on:click={() => {
	$s += 2;
}}>1</button>
<button id="e2" on:click={() => {
	a1++;
}}>2</button>
<button id="e3" on:click={() => {
	a1++;
}}>3</button>
