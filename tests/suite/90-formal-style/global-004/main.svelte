<script>
	let on = $state(true);
	let off = $state(false);
</script>

{#each [1,2] as _}<div><span class="c">t</span><div class="b">t</div></div>{/each}<em>t</em><i class="probe"></i>

<style>
	*.a :global .b {
		border-top-style: dotted;
	}
	.probe {
		outline-style: dotted;
	}
</style>
