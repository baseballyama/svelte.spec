<script>
	const values = ['<b>a</b>x', '<i>b</i>', null, '<u>c</u>'];
	let i = $state(0);
</script>

<button onclick={() => i++}>next</button>
<div>{@html values[i]}</div>
