<script>
	let name = $state('world');
</script>

<output>
	<svelte:boundary>
		{@const sync = 'sync'}
		{@const number = await Promise.resolve(5)}
		{@const after = number + 1}
		{@const { length, 0: first } = await '01234'}

		{#snippet greet()}
			{@const greeting = await `Hello, ${name}!`}
			<h1>{greeting}</h1>
			{#if number > 4}
				{@const count = await number}
				{#each { length: count }, index}
					{@const i = await index}
					{i}
				{/each}
			{/if}
		{/snippet}

		{@render greet()}
		{number} {sync} {after} {length} {first}
	</svelte:boundary>
</output>
