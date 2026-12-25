<div><svelte:boundary>{@html "<em></em>"}</svelte:boundary><p>t</p></div><i class="probe"></i>

<style>
	:global(em) ~ p {
		border-top-style: dotted;
	}
	.probe {
		outline-style: dotted;
	}
</style>
