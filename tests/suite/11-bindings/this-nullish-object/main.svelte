<script>
	let obj = $state({ a: { el: null } });
	let show = $state(true);
</script>

{#if show}
	<div bind:this={obj.a.el}></div>
{/if}
<button
	onclick={() => {
		obj.a = undefined;
		show = false;
	}}>hide</button
>
<output>{String(obj.a)}</output>
