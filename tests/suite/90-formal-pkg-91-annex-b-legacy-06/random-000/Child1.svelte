<script>
	import { s } from './stores.js';
	export let p1;
	export let q1;
	let a1 = 1;
	let b1 = 0;
	let o1 = { 0: 2, 1: 1 };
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
	a1 = 1;
	$: {
		b1 = q1;
		for (let i = 0; i < 2; i++) {
			a1 = b1;
			if (3 < p1) {
				break;
			}
		}
		console.log(4, $s);
	}
	$: {
		f1();
		p1++;
		console.log(7, q1 + 2);
	}
	$: console.log(8, a1);
	$: {
		a1 = a1;
		console.log(5, a1);
		console.log(6, $s + o1[1]);
	}
</script>

<p>{t()}</p>
<i>{a1}</i>
<i>{b1}</i>
<i>{p1}</i>
<i>{q1}</i>
<i>{$s}</i>
<i>{o1[0]}</i>
<i>{o1[1]}</i>
<button id="e1" on:click={() => {
	p1 += 1;
	p1 += 3;
}}>1</button>
<button id="e3" on:click={() => {
	a1++;
}}>3</button>
