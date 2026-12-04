<script>
	import Child from './Child.svelte';
	let on = $state(true);
	let off = $state(false);
</script>

<section>t</section><div><div class="c"><p>t</p><Child>tt<i slot="x">t</i>t</Child><Child>t<p class="c" slot="x">t</p><span class="c">t</span></Child></div><i>t</i><section class="a">t<Child>t<i slot="x">t</i></Child><i>t</i></section></div><section>t</section><Child><b slot="x">t</b><section>t</section><section>t</section></Child><i class="probe"></i>

<style>
	:root > section {
		border-top-style: dotted;
	}
	:root + .c {
		border-right-style: dotted;
	}
	.probe {
		outline-style: dotted;
	}
</style>
