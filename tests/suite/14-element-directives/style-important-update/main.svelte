<script>
	let color = $state('red');
</script>

<button onclick={() => (color = 'yellow')}>yellow</button>
<h1 style:background-color={color}>hello</h1>
<h1 style:background-color|important="{color}">hello</h1>
