<script>
	let n = $state(1);

	function f(value) {
		console.log(value);
		return value;
	}
</script>

{#if true}
	{@const a = f(n)}
	<b>{a}</b>
	<div>{#snippet s()}<i>{a}</i>{/snippet}{@render s()}</div>
{/if}
<button onclick={() => (n += 1)}>x</button>
