<script>
	let on = $state(true);
	let off = $state(false);
</script>

{#key on}<div class="a">t</div><span>t</span>{/key}<span>t</span><section class="b">t</section><div>{#if off}t{:else}{#if off}<b class="a">t</b>{:else}<p class="b">t</p>{/if}{/if}<span class="b">t</span></div><i class="probe"></i>

<style>
	span ~ span + .a {
		border-top-style: dotted;
	}
	.probe {
		outline-style: dotted;
	}
</style>
