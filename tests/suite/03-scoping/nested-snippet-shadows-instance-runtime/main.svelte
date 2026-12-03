<script>
	let s = $state(1);
</script>

<button onclick={() => s++}>inc</button>
<div>
	{#snippet s()}a{/snippet}
	{@render s()}
	{typeof s}
</div>
<p>{s}</p>
