<script>
	import Child from './Child.svelte';
	let on = $state(true);
	let off = $state(false);
</script>

t<p>t</p><section class="a">t<Child><b slot="x">t</b><i class="c">t</i>t</Child></section>t<i class="probe"></i>

<style>
	b + .a ~ .c {
		border-top-style: dotted;
	}
	p + b + b {
		border-right-style: dotted;
	}
	.probe {
		outline-style: dotted;
	}
</style>
