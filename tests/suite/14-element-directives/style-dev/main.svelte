<script>
	let color = $state('red');
</script>

<button onclick={() => (color = color ? null : 'red')}>toggle</button>
<p style="left: 1px; color: blue" style:color style:top|important="2px"></p>
