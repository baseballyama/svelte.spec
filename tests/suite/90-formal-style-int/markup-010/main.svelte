<script>
	import Child from './Child.svelte';
	let on = $state(true);
	let off = $state(false);
</script>

<Child><p>t</p><span class="b">t</span><i class="a">t</i></Child>{@html "<em></em>"}<span>t</span><i class="probe"></i>

<style>
	p + span + i {
		border-top-style: dotted;
	}
	.probe {
		outline-style: dotted;
	}
</style>
