<script>
	let on = $state(true);
	let off = $state(false);
</script>

{#key on}<p class="a"><b class="b a">t</b><b class="b c"><em>t</em><b>t</b><b>t</b></b></p><b>{#if off}<em>t</em><b>t</b>{:else}<svelte:element this={'span'}>t</svelte:element>{/if}<b>t</b></b>{/key}<b>t</b>{#each [] as _}<div><section><svelte:element this={'span'}>t</svelte:element></section>{#if on}<svelte:element this={'span'}>t</svelte:element><svelte:element this={'em'}>t</svelte:element>{:else}<svelte:element this={'b'}>t</svelte:element>{/if}<b><b class="c" id="y">t</b></b></div><svelte:element this={'div'}>t</svelte:element>{:else}<p class="b c">t</p>{/each}<i class="probe"></i>

<style>
	.c ~ .b {
		border-top-style: dotted;
	}
	b .c + *#y, .a > #y {
		border-right-style: dotted;
	}
	.probe {
		outline-style: dotted;
	}
</style>
