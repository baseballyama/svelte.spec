<script>
	import Child from './Child.svelte';
	let on = $state(true);
	let off = $state(false);
</script>

<p class="a">t</p><section><Child><i slot="x">t</i><section>t</section></Child><span>t</span></section><i class="probe"></i>

<style>
	:root ~ section {
		border-top-style: dotted;
	}
	:root ~ span {
		border-right-style: dotted;
	}
	.probe {
		outline-style: dotted;
	}
</style>
