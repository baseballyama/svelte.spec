<script>
	let on = $state(true);
	let off = $state(false);
</script>

{#key on}<section class="c">t</section>{/key}{#key on}{#if off}{#key on}<svelte:element this={'p'}>t</svelte:element>{/key}<em><svelte:element this={'span'}>t</svelte:element><svelte:element this={'em'} class="b">t</svelte:element><svelte:element this={'b'} class="b" id="x">t</svelte:element></em>{/if}<svelte:element this={'p'} class="c b">t</svelte:element>{/key}{#each [1,2] as _}<section><section class="b">t</section>{#each [1,2] as _}<svelte:element this={'section'}>t</svelte:element><div id="y">t</div>{:else}<svelte:element this={'em'}>t</svelte:element>{/each}</section>{:else}<b class="b"><b class="a c" id="x"><span class="b">t</span><svelte:element this={'em'} class="a" id="x">t</svelte:element></b></b>{/each}<i class="probe"></i>

<style>
	*, #x > #x {
		border-top-style: dotted;
	}
	p ~ .b > #x, .a > .b ~ p#y {
		border-right-style: dotted;
	}
	.probe {
		outline-style: dotted;
	}
</style>
