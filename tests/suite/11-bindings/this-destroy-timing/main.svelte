<script>
	import Child from './Child.svelte';
	let show = $state(true);
	let el = $state();
</script>

{#if show}
	<Child />
	<p bind:this={el}></p>
{/if}
<button
	onclick={() => {
		show = false;
	}}>hide</button
>
<output>{String(el?.tagName ?? el)}</output>
