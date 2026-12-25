<script>
	let b = $state('state');
	const set = () => (b = 'other');
</script>

<button onclick={set}>set</button>
{#await Promise.resolve('value')}
	<i>{b}</i>
{:then b}
	<b>{b}</b>
{/await}
<i>{b}</i>
