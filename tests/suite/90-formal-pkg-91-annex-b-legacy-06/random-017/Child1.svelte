<script>
	import Child from './Child2.svelte';
	export let p1;
	let a1 = 3;
	let b1 = 1;
	let o1 = { 0: 5, 1: 0 };
	function g1() {
		return a1 + 1;
	}
	function f1() {
		b1 = 7;
	}
	const t = () => {
		console.log('T', 1);
		return '';
	};
	$: console.log(11, g1() + p1);
	$: {
		console.log(9, a1);
		const h1 = () => {
			f1();
		};
		console.log(10, g1());
	}
	$: console.log(8, a1);
	$: y1 = p1;
	$: console.log(7, 4);
</script>

<p>{t()}</p>
<i>{a1}</i>
<i>{b1}</i>
<i>{p1}</i>
<i>{y1}</i>
<i>{o1[0]}</i>
<i>{o1[1]}</i>
<button id="e1" on:click={() => {
	a1 += 1;
	o1[0] = 8;
}}>1</button>
<button id="e4" on:click={() => {
	b1++;
}}>4</button>
<Child p2={y1} bind:q2={a1} />
