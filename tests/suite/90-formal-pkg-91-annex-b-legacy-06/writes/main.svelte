<script>
	import Child from './Child1.svelte';
	import { s } from './stores.js';
	let x = 1;
	let y = 1;
	const t = () => {
		console.log('T', 0);
		return '';
	};
	$: console.log(1, y);
</script>

<p>{t()}</p>
<i>{x}</i>
<i>{y}</i>
<i>{$s}</i>
<button id="e1" on:click={() => {
	x++;
}}>1</button>
<Child p={x} bind:q={y} />
