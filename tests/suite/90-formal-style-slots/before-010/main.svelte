<script>
	import Child from './Child.svelte';
	let on = $state(true);
	let off = $state(false);
</script>

<span class="a">t</span><div>t</div><div><section class="c">t</section><Child><b slot="x">t</b>t</Child><section class="c">t</section></div><i class="probe"></i>

<style>
	b + .c {
		border-top-style: dotted;
	}
	.probe {
		outline-style: dotted;
	}
</style>
