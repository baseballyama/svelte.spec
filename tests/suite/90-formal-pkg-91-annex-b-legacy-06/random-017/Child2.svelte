<script module>
	let m2 = 1;
</script>

<script>
	export let p2;
	export let q2;
	let a2 = 3;
	let b2 = 3;
	let o2 = { 0: 4, 1: 2 };
	function g2() {
		return a2 + 1;
	}
	function f2() {
		a2 = b2 + 1;
	}
	const t = () => {
		console.log('T', 2);
		return '';
	};
	$: y2 = b2 + 2;
	console.log(16, b2 + 2);
	$: {
		m2 = 1 + 2;
		(() => {
			console.log(13, m2 + q2);
			console.log(14, a2);
		})();
		console.log(15, p2 + m2);
	}
	$: {
		y2 += 2;
		const h2 = () => {
			a2 = $$props.r2;
		};
		console.log(12, g2());
	}
</script>

<p>{t()}</p>
<i>{a2}</i>
<i>{b2}</i>
<i>{p2}</i>
<i>{q2}</i>
<i>{y2}</i>
<i>{o2[0]}</i>
<i>{o2[1]}</i>
<button id="e2" on:click={() => {
	p2 = 8;
	y2 += 3;
}}>2</button>
<button id="e3" on:click={() => {
	b2++;
}}>3</button>
<button id="e5" on:click={() => {
	a2++;
}}>5</button>
