<script>
	let b = $state('state');
	const set = () => (b = 'other');
</script>

<button onclick={set}>set</button>
{#await { v: 'value' } then { v: b, w = b }}
	<i>{b}</i><i>{w}</i>
{/await}
