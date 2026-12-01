<script>
	let on = $state(false);
</script>

<div class:active={on}></div>

<style>
	.active {
		color: red;
	}
	div.active {
		color: blue;
	}
</style>
