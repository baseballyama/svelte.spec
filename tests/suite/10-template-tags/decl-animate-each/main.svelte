<script>
	function flip() {
		return {};
	}
</script>

<div>
	{#each [] as n (n)}
		{const a = n}
		<div animate:flip={a}></div>
	{/each}
</div>
