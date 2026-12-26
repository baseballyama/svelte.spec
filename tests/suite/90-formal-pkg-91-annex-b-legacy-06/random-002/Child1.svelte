<script>
	export let p1;
	export let q1;
	let a1 = 3;
	let b1 = 2;
	let o1 = { 0: 3, 1: 3 };
	function g1() {
		return a1 + 1;
	}
	function f1() {
		a1 = b1 + 1;
	}
	const t = () => {
		console.log('T', 1);
		return '';
	};
	$: ({ y1, b1 } = { y1: o1[0] + y1, b1: 0 });
	$: {
		console.log(4, 1);
		const h0 = () => {
			console.log(5, g1());
		};
		console.log(6, p1 + 1);
	}
	a1 = 4;
	$: {
		b1++;
		for (let i = 0; i < 2; i++) {
			a1 += 3;
			if (3 < 1) {
				break;
			}
		}
		console.log(7, $$props.p1);
	}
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
	b1 = 3;
}}>1</button>
<button id="e3" on:click={() => {
	a1++;
}}>3</button>
