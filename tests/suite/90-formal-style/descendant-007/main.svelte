<script>
	let on = $state(true);
	let off = $state(false);
</script>

<span>t</span><em class="c"><b><span><b class="b">t</b><b>t</b></span>{#key on}<em class="c a">t</em>{/key}<span><span class="a">t</span></span></b></em>{#if on}{#each [1,2] as _}<svelte:element this={'em'}><svelte:element this={'span'}>t</svelte:element></svelte:element>{:else}<div class="b c"><svelte:element this={'em'} class="b">t</svelte:element><em>t</em></div>{/each}<em class="c">t</em>{/if}<i class="probe"></i>

<style>
	.c .b > * {
		border-top-style: dotted;
	}
	.probe {
		outline-style: dotted;
	}
</style>
