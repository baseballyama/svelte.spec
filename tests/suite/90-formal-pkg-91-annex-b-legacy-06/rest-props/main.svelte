<script>
	import Child from './Child1.svelte';
	let b = 1;
	let c = 1;
	let d = 1;
	const t = () => {
		console.log('T', 0);
		return '';
	};
</script>

<p>{t()}</p>
<i>{b}</i>
<button id="e0" on:click={() => {
	b++;
}}>0</button>
<button id="e1" on:click={() => {
	b++;
	c++;
}}>1</button>
<button id="e2" on:click={() => {
	d++;
}}>2</button>
<button id="e3" on:click={() => {
	d++;
	b++;
}}>3</button>
<Child n={3} b={b} bind:c={c} d={d} />
