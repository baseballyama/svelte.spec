<script>
	let color = $state('red');
	let base = $state('left: 1px; color: blue');
</script>

<button onclick={() => (color = color === 'red' ? 'green' : 'red')}>color</button>
<button onclick={() => (base = 'top: 2px; color: black')}>base</button>
<p style={base} style:color></p>
