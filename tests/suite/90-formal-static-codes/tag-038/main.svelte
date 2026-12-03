<script>
	export let x;
</script>

{x}
{#if true}{@const a = c}{@const b = a}{@const c = b}{a}{/if}
