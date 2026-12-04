<script>
	import Child from './Child.svelte';
	let on = $state(true);
	let off = $state(false);
</script>

<Child>t<section><i class="c">t</i><div>t</div></section><b class="c" slot="x">t</b><i class="a">t</i></Child><Child><b slot="x">t</b><p class="c">t</p><i class="c">t</i></Child><i class="probe"></i>

<style>
	section > i :root {
		border-top-style: dotted;
	}
	section > p ~ :root {
		border-right-style: dotted;
	}
	.probe {
		outline-style: dotted;
	}
</style>
