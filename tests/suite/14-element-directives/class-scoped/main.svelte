<script>
	let on = $state(true);
</script>

<button onclick={() => (on = !on)}>toggle</button>
<div class:active={on}></div>

<style>
	.active {
		color: red;
	}
</style>
