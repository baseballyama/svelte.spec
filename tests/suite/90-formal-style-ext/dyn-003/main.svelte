<script>
	let on = $state(true);
	let off = $state(false);
</script>

<svelte:element this={'b'} class="b">t</svelte:element><b class="a">t</b><span class="a">t</span>{#key on}{#each [1,2] as _}<b class="b">t</b>{/each}<section>t</section>{/key}<i class="probe"></i>

<style>
	b + .a + .a {
		border-top-style: dotted;
	}
	.probe {
		outline-style: dotted;
	}
</style>
