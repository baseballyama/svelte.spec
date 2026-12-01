<script>
	export let x;
</script>

{#if x}<label>a <svelte:self /></label>{/if}
<label>b {@html x}</label>
