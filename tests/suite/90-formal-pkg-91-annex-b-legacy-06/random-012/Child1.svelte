<script>
	export let p1;
	let a1 = 0;
	let b1 = 1;
	let o1 = { 0: 1, 1: 5 };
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
	b1 = 1;
	$: console.log(4, y1);
	$: {
		f1();
		if (y1 < 1) {
			console.log(6, p1);
			break $;
		} else {
			f1();
		}
		console.log(7, $$props.p1);
	}
	$: {
		o1[1] = o1[1];
		for (let i = 0; i < 2; i++) {
			b1 = a1 + o1[0];
			if (3 < p1) {
				break;
			}
		}
		console.log(5, a1 + 3);
	}
	$: y1 = b1 + a1;
	$: {
		y1 = p1;
		b1 = y1;
		console.log(8, a1);
	}
</script>

<p>{t()}</p>
<i>{a1}</i>
<i>{b1}</i>
<i>{p1}</i>
<i>{y1}</i>
<i>{o1[0]}</i>
<i>{o1[1]}</i>
<button id="e1" on:click={() => {
	y1 += 2;
	b1 += 3;
}}>1</button>
<button id="e2" on:click={() => {
	a1++;
}}>2</button>
<button id="e3" on:click={() => {
	a1++;
}}>3</button>
