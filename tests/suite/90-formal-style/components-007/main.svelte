<script>
	let on = $state(true);
	let off = $state(false);
</script>

{#if off}{#key on}{#if on}<div>t</div><div>t</div>{:else}<section>t</section>{/if}<b class="b" id="x">t</b>{/key}{/if}<i class="probe"></i>

<style>
	em #x {
		border-top-style: dotted;
	}
	.a {
		border-right-style: dotted;
	}
	.b p#y {
		border-bottom-style: dotted;
	}
	.probe {
		outline-style: dotted;
	}
</style>
