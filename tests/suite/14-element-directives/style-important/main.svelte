<script>
	let on = $state(true);
</script>

<button onclick={() => (on = !on)}>toggle</button>
<p style:color|important={on ? 'red' : 'blue'} style:left="1px"></p>
