<script>
	let hidden = $state(true);
	const rest = { id: '1' };
</script>

<button onclick={() => (hidden = !hidden)}>toggle</button>
<div {...rest} hidden={hidden}>a</div>
<div {...{ translate: false }}>b</div>
<div {...{ translate: true }}>c</div>
<div {...{ translate: 'no' }}>d</div>
