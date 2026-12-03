<script>
	import Child from './Child.svelte';
	let on = $state(true);
	let off = $state(false);
</script>

<em><span class="a">t</span></em><b class="c">t</b>{#key on}<Child><span class="a">t</span></Child>{/key}<i class="probe"></i>

<style>
	span {
		border-top-style: dotted;
	}
	.probe {
		outline-style: dotted;
	}
</style>
