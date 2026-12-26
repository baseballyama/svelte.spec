<script module>
	let m1 = 2;
</script>

<script>
	import { s } from './stores.js';
	export let p1;
	export let q1;
	let a1 = 3;
	let b1 = 2;
	let o1 = { 0: 0, 1: 3 };
	function g1() {
		return a1 + 1;
	}
	function f1() {
		a1 = 7;
	}
	const t = () => {
		console.log('T', 1);
		return '';
	};
	b1 = 0;
	$: {
		m1 = b1 + 2;
		(() => {
			console.log(4, b1 + q1);
			console.log(5, q1 + q1);
		})();
		console.log(6, p1 + 3);
	}
	$: {
		b1 = b1 + 3;
		if (q1 < 3) {
			console.log(10, g1());
			break $;
		} else {
			b1 += 1;
		}
		console.log(11, $$props.r1 + $s);
	}
	$: {
		console.log(7, q1);
		{
			const v = 0 + 1;
			console.log(8, v);
			m1 = v;
		}
		console.log(9, g1());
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
}}>1</button>
<button id="e2" on:click={() => {
	a1++;
}}>2</button>
<button id="e3" on:click={() => {
	b1++;
}}>3</button>
