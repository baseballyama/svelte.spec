<script>
	import Child from './Child.svelte';
	let on = $state(true);
	let off = $state(false);
</script>

<Child><b slot="x">t</b><p>t</p></Child><span class="a">t</span>t<div>t</div><i class="probe"></i>

<style>
	b + p + span {
		border-top-style: dotted;
	}
	b + p + .a {
		border-right-style: dotted;
	}
	.probe {
		outline-style: dotted;
	}
</style>
