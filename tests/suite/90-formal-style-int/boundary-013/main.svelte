<script>
	function fail() {
		throw new Error('x');
	}
</script>

<div><svelte:boundary>{fail()}<span>t</span>{#snippet failed()}<i>t</i>{/snippet}</svelte:boundary></div><i class="probe"></i>

<style>
	section i {
		border-top-style: dotted;
	}
	.probe {
		outline-style: dotted;
	}
</style>
