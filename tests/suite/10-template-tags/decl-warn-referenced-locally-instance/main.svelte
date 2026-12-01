<script>
	let a = $state(0);
</script>

{const b = a}
{#if true}
	{@const c = a}
	{c}
{/if}
{b}
