<script>
	export let v;
	export let w;
	const t = () => {
		console.log('T', 2);
		return '';
	};
	$: w = v + 100;
	$: console.log(3, w);
</script>

<p>{t()}</p>
<i>{w}</i>
<button id="e1" on:click={() => {
	w = 1;
}}>1</button>
