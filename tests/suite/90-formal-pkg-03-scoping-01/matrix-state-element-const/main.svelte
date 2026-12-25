<script>
	let b = $state('state');
	const set = () => (b = 'other');
</script>

<button onclick={set}>set</button>
<div>
	{const b = 'inner'}
	<i>{b}</i><p>{b}</p>
</div>
<i>{b}</i>
