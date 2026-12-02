<script>
	const props = { class: 'hello' };
	let changed = $state('');
</script>

<div {...props} ona={() => (changed = 'a')} onb={() => (changed = 'b')}>{changed}</div>
<input {...props} oninput={() => (changed = 'input')} />
