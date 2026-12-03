<script>
	let on = $state(true);
	let off = $state(false);
</script>

<b>{#each [1] as _}<span class="a">t</span><span class="a">t</span>{/each}<em class="c b">t</em></b><i class="probe"></i>

<style>
	.c > :global(.a) {
		border-top-style: dotted;
	}
	.a:global(.a), #x #x:global(.c) {
		border-right-style: dotted;
	}
	div.a ~ em :global em.a {
		border-bottom-style: dotted;
	}
	.probe {
		outline-style: dotted;
	}
</style>
