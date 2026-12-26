<script>
	function f(name) {
		console.log(name);
		return name;
	}
</script>

{#if true}
	{const a = f('a')}
	<div>{#snippet s()}<i>{a}</i>{/snippet}{@render s()}</div>
{/if}
