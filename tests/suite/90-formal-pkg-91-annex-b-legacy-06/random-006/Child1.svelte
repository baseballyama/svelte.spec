<script>
	export let q1;
	let a1 = 2;
	let b1 = 1;
	let o1 = { 0: 1, 1: 3 };
	function g1() {
		return a1 + 1;
	}
	function f1() {
		b1 = 5;
	}
	const t = () => {
		console.log('T', 1);
		return '';
	};
	$: ({ y1, b1 } = { y1: $$props.p1, b1: q1 + g1() });
	$: {
		f1();
		a1 = y1;
		console.log(8, q1);
	}
	$: console.log(7, b1);
	a1 = 0;
	$: console.log(10, o1[1]);
	$: console.log(9, q1 + q1);
</script>

<p>{t()}</p>
<i>{a1}</i>
<i>{b1}</i>
<i>{q1}</i>
<i>{y1}</i>
<i>{o1[0]}</i>
<i>{o1[1]}</i>
<button id="e1" on:click={() => {
	a1 += 2;
	y1 += 1;
}}>1</button>
<button id="e3" on:click={() => {
	b1++;
}}>3</button>
