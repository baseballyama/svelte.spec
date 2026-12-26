<script>
	import Child from './Child1.svelte';
	let x = 1;
	let y = 1;
	let z = 1;
	const t = () => {
		console.log('T', 0);
		return '';
	};
</script>

<p>{t()}</p>
<i>{x}</i>
<i>{y}</i>
<i>{z}</i>
<button id="e0" on:click={() => {
	x++;
}}>0</button>
<button id="e2" on:click={() => {
	x = 9;
}}>2</button>
<button id="e3" on:click={() => {
	x++;
}}>3</button>
<button id="e5" on:click={() => {
	z++;
	y = 0;
}}>5</button>
<Child p={x} bind:q={y} r={z} n={4} />
