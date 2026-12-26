<script>
	import Child from './Child2.svelte';
	export let x;
	export let v;
	export let w;
	const t = () => {
		console.log('T', 1);
		return '';
	};
	$: v = x + 10;
	$: console.log(2, v + w);
</script>

<p>{t()}</p>
<i>{v}</i>
<button id="e2" on:click={() => {
	v = 4;
}}>2</button>
<Child v={v} bind:w={w} />
