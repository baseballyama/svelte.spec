<script>
	import Child from './Child.svelte';
	let on = $state(true);
	let off = $state(false);
</script>

<div class="a"><p>t</p>t</div><section><Child><b slot="x">t</b>t</Child></section>t<i class="probe"></i>

<style>
	b + section ~ section {
		border-top-style: dotted;
	}
	.probe {
		outline-style: dotted;
	}
</style>
