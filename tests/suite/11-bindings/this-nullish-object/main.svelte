<script>
	let obj = $state({ a: { el: null } });
	let show = $state(true);
	let saved;
</script>

{#if show}
	<div bind:this={obj.a.el}></div>
{/if}
<button
	onclick={() => {
		saved = obj.a;
		obj.a = undefined;
	}}>clear</button
>
<button onclick={() => (show = false)}>hide</button>
<button onclick={() => console.log(String(obj.a), saved.el === null ? null : saved.el?.tagName)}>log</button>
