<script>
	let on = $state(true);
	let off = $state(false);
</script>

<p><span>t</span></p><em><em class="a"><em>t</em></em></em>{#if off}<p class="a"><span class="a b">t</span><span>t</span></p><p class="b c"><span class="c">t</span></p>{:else}{#if off}<div class="a c">t</div><em>t</em>{:else}<div>t</div>{/if}<b id="y"><span class="c">t</span><em class="c">t</em></b>{/if}<i class="probe"></i>

<style>
	section:has(b, .a) {
		border-top-style: dotted;
	}
	.probe {
		outline-style: dotted;
	}
</style>
