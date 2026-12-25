<script>
	let props = $props();
</script>

{#if props.a}a{:else if props.$$x}b{/if}
