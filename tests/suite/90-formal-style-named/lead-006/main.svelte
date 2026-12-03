<script>
	import Child from './Child.svelte';
	let on = $state(true);
	let off = $state(false);
</script>

<i class="a">t</i>{#if off}<section><Child>t<b slot="x">t</b><i class="c">t</i></Child></section>{/if}<i class="probe"></i>

<style>
	:global(body) i + i {
		border-top-style: dotted;
	}
	:global(body) .a + .a {
		border-right-style: dotted;
	}
	.probe {
		outline-style: dotted;
	}
</style>
