<script>
	let on = $state(true);
</script>

<button onclick={() => (on = !on)}>toggle</button>
<p style="background-color: blue; left: 1px" style:Background-Color={on ? 'green' : null}></p>
