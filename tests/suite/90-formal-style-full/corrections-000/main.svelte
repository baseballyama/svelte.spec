<script>
	import Child from './Child.svelte';
	let on = $state(true);
</script>

{#if on}<Child><i>t</i></Child>{/if}<p>t</p><i class="probe"></i>

<style>
	i + p {
		border-top-style: dotted;
	}
	p + i {
		border-right-style: dotted;
	}
	i ~ p {
		border-bottom-style: dotted;
	}
	p ~ i {
		border-left-style: dotted;
	}
	.probe {
		outline-style: dotted;
	}
</style>
