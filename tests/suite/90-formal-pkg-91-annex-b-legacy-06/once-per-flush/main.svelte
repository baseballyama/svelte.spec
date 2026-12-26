<script>
	import Child from './Child1.svelte';
	let x = 1;
	let v = 0;
	let w = 0;
	const t = () => {
		console.log('T', 0);
		return '';
	};
	$: console.log(1, x + (v + w));
</script>

<p>{t()}</p>
<i>{x}</i>
<i>{v}</i>
<i>{w}</i>
<button id="e0" on:click={() => {
	x = 2;
	v = 5;
	x = 3;
}}>0</button>
<Child x={x} bind:v={v} bind:w={w} />
