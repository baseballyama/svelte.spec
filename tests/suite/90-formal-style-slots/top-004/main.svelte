<script>
	import Child from './Child.svelte';
	let on = $state(true);
	let off = $state(false);
</script>

<div class="c">t</div><section><Child><span>t</span><i class="a">t</i><span>t</span><b slot="x">t</b></Child>t</section><i class="probe"></i>

<style>
	b ~ p + .c {
		border-top-style: dotted;
	}
	div ~ .c + b {
		border-right-style: dotted;
	}
	.probe {
		outline-style: dotted;
	}
</style>
