<div>
	<svelte:boundary>
		<p>{await new Promise(() => {})}</p>

		{#snippet pending()}
			<span class="pending">pending</span>
		{/snippet}
	</svelte:boundary>
</div>

<style>
	div > .pending { color: red; }
</style>
