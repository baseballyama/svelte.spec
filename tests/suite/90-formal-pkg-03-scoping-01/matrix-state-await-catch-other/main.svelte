<script>
	let b = $state('state');
	const set = () => (b = 'other');
</script>

<button onclick={set}>set</button>
{#await Promise.reject('error')}
	<i>{b}</i>
{:then b}
	<b>{b}</b>
{:catch e}
	<b>{e}</b><b>{b}</b>
{/await}
<i>{b}</i>
