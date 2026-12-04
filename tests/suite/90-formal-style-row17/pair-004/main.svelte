<script>
	import Child from './Child.svelte';
	let on = $state(true);
	let off = $state(false);
</script>

<Child><section class="c">t</section><i class="c" slot="x">t</i></Child><Child><i slot="x">t</i><section>t</section></Child>t<i class="probe"></i>

<style>
	:root p {
		border-top-style: dotted;
	}
	:root > i {
		border-right-style: dotted;
	}
	.probe {
		outline-style: dotted;
	}
</style>
