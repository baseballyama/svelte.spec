<script>
	let type = $state('');
</script>

<button onclick={function (event) { type = event.type; }}>x</button>
<output>{type}</output>
