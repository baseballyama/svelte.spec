<script>
	let on = $state(true);
</script>

<div>{#if on}{@html "<em></em>"}{/if}<p>t</p></div><i class="probe"></i>

<style>
	:global(em) + p {
		border-top-style: dotted;
	}
	.probe {
		outline-style: dotted;
	}
</style>
