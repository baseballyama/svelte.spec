<script>
	let b = $state('state');
	const set = () => (b = 'other');
</script>

<button onclick={set}>set</button>
{#await Promise.reject('error')}
	<i>pending</i>
{:then b}
	<b>{b}</b>
{:catch b}
	<b>{b}</b>{#if true}<b>{b}</b>{/if}
{/await}
