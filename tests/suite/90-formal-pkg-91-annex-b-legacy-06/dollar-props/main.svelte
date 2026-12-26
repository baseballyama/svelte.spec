<script>
	import Child from './Child1.svelte';
	let a = 1;
	let b = 1;
	let c = 1;
	const t = () => {
		console.log('T', 0);
		return '';
	};
</script>

<p>{t()}</p>
<i>{a}</i>
<i>{b}</i>
<i>{c}</i>
<button id="e0" on:click={() => {
	b++;
}}>0</button>
<button id="e1" on:click={() => {
	c++;
}}>1</button>
<button id="e2" on:click={() => {
	a++;
}}>2</button>
<button id="e3" on:click={() => {
	b = 2;
}}>3</button>
<Child a={a} b={b} bind:c={c} k={6} />
