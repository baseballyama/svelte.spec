<script>
	export let p;
	export let r;
	const t = () => {
		console.log('T', 1);
		return '';
	};
	$: console.log(1, p[0]);
	$: d = p[1] + r[0];
	$: console.log(2, d);
</script>

<p>{t()}</p>
<i>{p[0]}</i>
<i>{d}</i>
<button id="e2" on:click={() => {
	r[0]++;
}}>2</button>
