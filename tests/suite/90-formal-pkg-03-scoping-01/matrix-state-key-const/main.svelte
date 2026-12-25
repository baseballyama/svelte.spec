<script>
	let b = $state('state');
	const set = () => (b = 'other');
</script>

<button onclick={set}>set</button>
<i>{b}</i>
{#key b}
	{@const b = 'inner'}
	<p title={b}>{b}</p>
{/key}
<i>{b}</i>
