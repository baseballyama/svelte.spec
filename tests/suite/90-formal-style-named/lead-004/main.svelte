<script>
	import Child from './Child.svelte';
	let on = $state(true);
	let off = $state(false);
</script>

<Child><span>t</span><p>t</p><b slot="x">t</b>{#if on}<i>t</i>{/if}</Child>t<Child><div class="a">t</div><b slot="x">t</b><p class="a">t</p>t</Child>{#if off}t{/if}<i class="probe"></i>

<style>
	:global(main) p + i {
		border-top-style: dotted;
	}
	.probe {
		outline-style: dotted;
	}
</style>
