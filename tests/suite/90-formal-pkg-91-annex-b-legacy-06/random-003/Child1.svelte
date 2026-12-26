<script module>
	let m1 = 5;
</script>

<script>
	export let p1;
	let a1 = 2;
	let b1 = 0;
	let o1 = { 0: 3, 1: 4 };
	function g1() {
		return a1 + 1;
	}
	function f1() {
		b1 = 4;
	}
	const t = () => {
		console.log('T', 1);
		return '';
	};
	$: {
		m1++;
		(() => {
			b1 = b1;
			console.log(9, $$props.p1 + 1);
		})();
		console.log(10, 2);
	}
	$: {
		f1();
		console.log(7, b1 + g1());
		console.log(8, m1);
	}
	$: y1 = b1;
</script>

<p>{t()}</p>
<i>{a1}</i>
<i>{b1}</i>
<i>{p1}</i>
<i>{y1}</i>
<i>{o1[0]}</i>
<i>{o1[1]}</i>
<button id="e1" on:click={() => {
	a1 += 3;
}}>1</button>
<button id="e2" on:click={() => {
	a1++;
}}>2</button>
<button id="e4" on:click={() => {
	a1++;
}}>4</button>
