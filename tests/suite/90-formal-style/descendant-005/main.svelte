<script>
	let on = $state(true);
	let off = $state(false);
</script>

<span>t</span>{#each [1,2] as _}{#each [1,2] as _}{#each [1] as _}<svelte:element this={'b'} class="b">t</svelte:element>{:else}<b class="b">t</b>{/each}{/each}<svelte:element this={'b'} class="a c"><span class="a" id="x">t</span><span><em>t</em><svelte:element this={'b'}>t</svelte:element><b class="c">t</b></span></svelte:element>{/each}<i class="probe"></i>

<style>
	div#x {
		border-top-style: dotted;
	}
	em.c #y {
		border-right-style: dotted;
	}
	.probe {
		outline-style: dotted;
	}
</style>
