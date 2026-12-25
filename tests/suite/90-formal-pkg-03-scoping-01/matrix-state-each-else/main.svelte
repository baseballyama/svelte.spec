<script>
	let b = $state('state');
	const set = () => (b = 'other');
</script>

<button onclick={set}>set</button>
{#each [] as b}
	<i>{b}</i>
{:else}
	<i>{b}</i>
{/each}
