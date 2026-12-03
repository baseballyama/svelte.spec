<script>
	let on = $state(true);
	let off = $state(false);
</script>

{#if off}<section class="c"><section class="c b">t</section>{#if on}<span>t</span>{:else}<em class="c">t</em><svelte:element this={'p'} class="a">t</svelte:element>{/if}<span><svelte:element this={'b'} class="b">t</svelte:element><b class="c a">t</b></span></section>{/if}<b class="c">t</b><b class="c" id="y">t</b><i class="probe"></i>

<style>
	#x ~ section.c + .c, #y + .c {
		border-top-style: dotted;
	}
	#y, b ~ span + .b {
		border-right-style: dotted;
	}
	.probe {
		outline-style: dotted;
	}
</style>
