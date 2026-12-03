<script>
	let on = $state(true);
	let off = $state(false);
</script>

<svelte:element this={'span'} class="b"><b><span>t</span><span><span>t</span><span>t</span><span class="a">t</span></span></b></svelte:element>{#if off}{#each [] as _}<p class="a c" id="x"><svelte:element this={'em'} class="a">t</svelte:element><em>t</em></p>{:else}<span>t</span>{/each}<span>t</span>{/if}<div>t</div><i class="probe"></i>

<style>
	b > .a > .a, div {
		border-top-style: dotted;
	}
	p.a {
		border-right-style: dotted;
	}
	.probe {
		outline-style: dotted;
	}
</style>
