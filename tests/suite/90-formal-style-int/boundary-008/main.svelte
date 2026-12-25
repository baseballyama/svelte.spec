<script>
	let on = $state(true);
</script>

<p>t</p><svelte:boundary>{#if on}<i>t</i>{/if}<span>t</span></svelte:boundary><i class="probe"></i>

<style>
	p ~ span {
		border-top-style: dotted;
	}
	.probe {
		outline-style: dotted;
	}
</style>
