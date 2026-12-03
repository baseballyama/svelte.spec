<script>
	let on = $state(true);
	let off = $state(false);
</script>

<p class="b">t</p><b>t</b>{#key on}<div class="a">t</div>{#if off}{#if off}<section>t</section><p class="a">t</p>{:else}<section>t</section><span class="a">t</span>{/if}{#if off}<div class="b">t</div>{/if}{/if}{/key}<i class="probe"></i>

<style>
	.b + b + .a {
		border-top-style: dotted;
	}
	.probe {
		outline-style: dotted;
	}
</style>
