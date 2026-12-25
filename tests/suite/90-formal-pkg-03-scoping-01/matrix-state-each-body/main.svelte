<script>
	let b = $state('state');
	const set = () => (b = 'other');
</script>

<button onclick={set}>set</button>
{#each [b] as outer}
	{@const b = 'inner'}
	<i>{outer}</i><i>{b}</i>
{:else}
	<i>{b}</i>
{/each}
<i>{b}</i>
