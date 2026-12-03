<script>
	let on = $state(true);
	let off = $state(false);
</script>

{#if on}{#if on}<p id="y">t</p>{/if}{#if on}<p>t</p>{/if}{/if}<i class="probe"></i>

<style>
	#y, span {
		border-top-style: dotted;
	}
	b + .c {
		border-right-style: dotted;
	}
	.probe {
		outline-style: dotted;
	}
</style>
