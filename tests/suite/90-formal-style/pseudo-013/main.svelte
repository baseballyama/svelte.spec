<script>
	let on = $state(true);
	let off = $state(false);
</script>

{#each [] as _}<p class="a b">t</p>{/each}<i class="probe"></i>

<style>
	.a > b#x:is(section.b #y), #x:is(section.b #y) {
		border-top-style: dotted;
	}
	.probe {
		outline-style: dotted;
	}
</style>
