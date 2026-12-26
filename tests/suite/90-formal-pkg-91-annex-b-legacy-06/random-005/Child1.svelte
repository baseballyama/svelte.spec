<script>
	export let p1;
	export let q1;
	let a1 = 1;
	let b1 = 3;
	let o1 = { 0: 4, 1: 1 };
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
	console.log(9, y1 + 1);
	$: {
		y1 = q1;
		{
			const v = a1;
			console.log(5, v);
			b1 = v;
		}
		console.log(6, b1);
	}
	$: ({ y1, b1 } = { y1: q1 + 3, b1: y1 + p1 });
	$: {
		y1 = q1;
		if (p1 < 6) {
			o1[0]++;
		} else {
			y1 = p1 + 3;
		}
		console.log(7, $$props.p1);
	}
	$: console.log(8, y1 + q1);
</script>

<p>{t()}</p>
<i>{a1}</i>
<i>{b1}</i>
<i>{p1}</i>
<i>{q1}</i>
<i>{y1}</i>
<i>{o1[0]}</i>
<i>{o1[1]}</i>
<button id="e1" on:click={() => {
	b1 += 2;
	p1 += 3;
}}>1</button>
<button id="e2" on:click={() => {
	b1++;
}}>2</button>
