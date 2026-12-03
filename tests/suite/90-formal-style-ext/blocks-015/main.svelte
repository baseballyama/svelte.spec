<script>
	let on = $state(true);
	let off = $state(false);
</script>

{#each [1,2] as _}<b class="b">t</b>{/each}<p class="b">t</p><p>t</p><i class="probe"></i>

<style>
	p + p {
		border-top-style: dotted;
	}
	.probe {
		outline-style: dotted;
	}
</style>
