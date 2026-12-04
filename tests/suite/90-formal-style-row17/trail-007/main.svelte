<script>
	let on = $state(true);
	let off = $state(false);
</script>

<span class="a">t</span>{#if off}{#if on}<p class="a">t</p>t{/if}<section>t</section>{/if}<i class="probe"></i>

<style>
	.a :root {
		border-top-style: dotted;
	}
	span > :root {
		border-right-style: dotted;
	}
	.probe {
		outline-style: dotted;
	}
</style>
