<script>
	let on = $state(true);
	let off = $state(false);
</script>

<div>t</div><p>t</p><i class="probe"></i>

<style>
	div > :root {
		border-top-style: dotted;
	}
	.a ~ :root {
		border-right-style: dotted;
	}
	.probe {
		outline-style: dotted;
	}
</style>
