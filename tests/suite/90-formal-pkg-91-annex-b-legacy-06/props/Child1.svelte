<script>
	export let p;
	export let q;
	export let r;
	export let n;
	const t = () => {
		console.log('T', 1);
		return '';
	};
	$: console.log(1, p);
	$: console.log(2, q);
	$: console.log(3, p + r);
	$: console.log(4, n);
	$: d = p + q;
</script>

<p>{t()}</p>
<i>{p}</i>
<i>{q}</i>
<i>{r}</i>
<i>{d}</i>
<button id="e1" on:click={() => {
	p = 9;
}}>1</button>
<button id="e4" on:click={() => {
	q++;
}}>4</button>
<button id="e6" on:click={() => {
	n++;
}}>6</button>
