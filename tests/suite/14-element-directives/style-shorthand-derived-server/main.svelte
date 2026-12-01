<script>
	let hue = $state('red');
	const color = $derived(hue);
	const props = { id: 'b' };
</script>

<p style:color>a</p>
<p style:color {...props}>b</p>
