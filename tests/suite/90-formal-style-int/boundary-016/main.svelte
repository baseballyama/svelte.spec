<script>
	function fail() {
		throw new Error('x');
	}
</script>

<p>t</p><svelte:boundary>{fail()}<span>t</span>{#snippet failed()}<i>t</i>{/snippet}</svelte:boundary><b>t</b><i class="probe"></i>

<style>
	b ~ i {
		border-top-style: dotted;
	}
	.probe {
		outline-style: dotted;
	}
</style>
