<script>
	let on = $state(true);
	let off = $state(false);
</script>

<b class="b c" id="y">t</b>{#if on}<p>t</p>{#each [] as _}{#each [1,2] as _}<svelte:element this={'b'} class="a">t</svelte:element>{/each}{/each}{/if}<i class="probe"></i>

<style>
	div.a {
		border-top-style: dotted;
	}
	div > section {
		border-right-style: dotted;
	}
	.probe {
		outline-style: dotted;
	}
</style>
