<script>
	let rest = $state(undefined);
</script>

<input {...rest} oninput={() => console.log('input')} onping={() => console.log('ping')} />
{!rest ? (rest = { title: 't' }) : ''}
