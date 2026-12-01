<script>
	let depth = $state(1);
</script>

{#snippet a(n)}
	<div>{#if n}{@render b(n - 1)}{/if}</div>
{/snippet}

{#snippet b(n)}
	<div>{#if n}{@render a(n - 1)}{/if}</div>
{/snippet}

{#snippet c(n)}
	<span>{#if n}{@render c(n - 1)}{/if}</span>
	<span></span>
{/snippet}

{@render a(depth)}
{@render c(depth)}

<style>
	div div { color: red; }
	div > div { color: red; }
	div:has(div) { color: red; }
	span:has(~ span) { color: red; }
</style>
