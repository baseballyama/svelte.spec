<script>
	import Child from './Child1.svelte';
	let o = { 0: 1, 1: 2 };
	let q = { 0: 3 };
	const t = () => {
		console.log('T', 0);
		return '';
	};
</script>

<p>{t()}</p>
<i>{o[0]}</i>
<i>{q[0]}</i>
<button id="e0" on:click={() => {
	o[0]++;
}}>0</button>
<button id="e1" on:click={() => {
	q[0] = 9;
}}>1</button>
<button id="e3" on:click={() => {
	o[1]++;
	o[1]++;
}}>3</button>
<Child p={o} bind:r={q} />
