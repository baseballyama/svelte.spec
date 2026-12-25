<script>
	let b = $state('state');
	const set = () => (b = 'other');
</script>

<button onclick={set}>set</button>
{#if true}
	{@const b = 'inner'}
	<i>{b}</i>
	{#if true}<i>{b}</i>{/if}
{:else}
	<i>{b}</i>
{/if}
{#if false}{@const b = 'other'}{b}{:else}<i>{b}</i>{/if}
<i>{b}</i>
