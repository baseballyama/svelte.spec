<script>
	let on = $state(true);
	let off = $state(false);
</script>

{#if off}<div>t</div><div>t</div>{:else}<span class="a"><span>t</span><em class="b c">t</em></span><p class="b a"><em class="c">t</em></p>{/if}<i class="probe"></i>

<style>
	section:where(.b .a) {
		border-top-style: dotted;
	}
	.probe {
		outline-style: dotted;
	}
</style>
