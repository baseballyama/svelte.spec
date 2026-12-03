<script>
	let on = $state(true);
	let off = $state(false);
</script>

{#if off}t{:else}<p class="a">t</p>{/if}<span class="a">t</span>{#if off}{#if off}{#if off}<section>t</section><b class="b">t</b>{/if}<b>t</b>{/if}<b class="b">t</b>{:else}<span>t</span><b class="b">t</b>{/if}<p class="a">t</p><i class="probe"></i>

<style>
	p ~ .a ~ p {
		border-top-style: dotted;
	}
	.probe {
		outline-style: dotted;
	}
</style>
