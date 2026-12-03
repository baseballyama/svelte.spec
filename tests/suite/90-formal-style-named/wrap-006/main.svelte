<script>
	import Child from './Child.svelte';
	let on = $state(true);
	let off = $state(false);
</script>

<Child><p>t</p><b slot="x">t</b>{#if off}<section>t</section>{/if}</Child><Child><b slot="x">t</b><i>t</i></Child><i class="probe"></i>

<style>
	p ~ i {
		border-top-style: dotted;
	}
	p ~ i ~ i {
		border-right-style: dotted;
	}
	.probe {
		outline-style: dotted;
	}
</style>
